"""End-to-end MORPH compiler pipeline with 5-stage trust boundary, semantic audit, and bounded local repair."""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from .ast_nodes import TheoremAST
from .backend.lean_emitter import EmittedLean, emit_lean
from .backend.verifier import VerificationResult, verify_lean_code
from .diagnostics import (
    AxiomAudit,
    Diagnostic,
    DiagnosticSeverity,
    ProofStatus,
    SourceMap,
    StatementCheckResult,
    TrustStages,
)
from .frontends.discourse_frontend import parse_discourse
from .frontends.python_frontend import parse_python_proof
from .frontends.tex_frontend import parse_tex_statement
from .information.metrics import ProofComplexityProfile, compute_proof_complexity
from .information.semantic_compression import DAGCompressionStats, compress_proof_dag
from .ir import HaveNode, IRNode, ProofIR, print_ir
from .linguistics.discourse_context import DiscourseAnalysisReport, parse_rich_discourse
from .passes.cert_builder import (
    MatrixCertificateBundle,
    TranslationCertificateBundle,
    build_matrix_translation_certificate,
    build_translation_certificate,
)
from .passes.context_pressure_scheduling import ContextSchedulingStats, schedule_for_context_pressure
from .passes.dependency import analyze_and_schedule
from .passes.independent_oracle import render_independent_source_statement
from .passes.lean_translation_bridge import (
    BOUNDARY_UNVERIFIED_PYTHON,
    BOUNDARY_VERIFIED_LEAN,
    ForwardTranslationReceipt,
    try_verified_forward_translation,
)
from .passes.lowering import lower_ast_to_ir
from .passes.semantic_audit import audit_elaborated_lean_type, run_ir_semantic_audit
from .passes.statement_check import verify_statement_preservation
from .passes.theorem_registry import TheoremRegistry
from .passes.typecheck import typecheck_ir
from .security import scan_source_security, validate_identifier
from .semantics.attribute_constraints import AttributeEvalResult, evaluate_ir_attributes
from .semantics.tree_transducer import (
    FrontendTransducerCertificate,
    build_frontend_transducer_certificate,
)
from .types import SubspaceType


@dataclass
class LocalRepairAction:
    """Record of a bounded local repair applied to a single IR node."""

    ir_node_id: str
    previous_rule: str
    new_rule: str
    reason: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "ir_node_id": self.ir_node_id,
            "previous_rule": self.previous_rule,
            "new_rule": self.new_rule,
            "reason": self.reason,
        }


@dataclass
class CompilationResult:
    """Complete structured result of a MORPH compilation/verification run."""

    status: ProofStatus
    theorem_name: str
    frontend: str
    profile: str
    ir: ProofIR | None = None
    ir_text: str = ""
    lean_code: str = ""
    source_map: SourceMap = field(default_factory=SourceMap)
    diagnostics: list[Diagnostic] = field(default_factory=list)
    statement_check: StatementCheckResult | None = None
    axiom_audit: AxiomAudit | None = None
    trust_stages: TrustStages = field(default_factory=TrustStages)
    translation_certificate: TranslationCertificateBundle | None = None
    matrix_certificate: MatrixCertificateBundle | None = None
    repairs_applied: list[LocalRepairAction] = field(default_factory=list)
    lean_file: str | None = None
    #  structured linguistics, semantics, compression & complexity reports
    discourse_report: DiscourseAnalysisReport | None = None
    attribute_eval: AttributeEvalResult | None = None
    frontend_cert: FrontendTransducerCertificate | None = None
    dag_compression: DAGCompressionStats | None = None
    context_scheduling: ContextSchedulingStats | None = None
    complexity_profile: ProofComplexityProfile | None = None
    translation_boundary: str = BOUNDARY_UNVERIFIED_PYTHON
    verified_translation_boundary: ForwardTranslationReceipt | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "status": self.status.value,
            "theorem_name": self.theorem_name,
            "frontend": self.frontend,
            "profile": self.profile,
            "translation_boundary": self.translation_boundary,
            "verified_translation_boundary": (
                self.verified_translation_boundary.to_dict()
                if self.verified_translation_boundary
                else None
            ),
            "trust_stages": self.trust_stages.to_dict(),
            "translation_certificate": (
                self.translation_certificate.to_dict() if self.translation_certificate else None
            ),
            "matrix_certificate": (
                self.matrix_certificate.to_dict() if self.matrix_certificate else None
            ),
            "frontend_cert": self.frontend_cert.to_dict() if self.frontend_cert else None,
            "discourse_report": self.discourse_report.to_dict() if self.discourse_report else None,
            "attribute_eval": self.attribute_eval.to_dict() if self.attribute_eval else None,
            "dag_compression": self.dag_compression.to_dict() if self.dag_compression else None,
            "context_scheduling": self.context_scheduling.to_dict() if self.context_scheduling else None,
            "complexity_profile": self.complexity_profile.to_dict() if self.complexity_profile else None,
            "ir": self.ir.to_dict() if self.ir else None,
            "ir_text": self.ir_text,
            "lean_code": self.lean_code,
            "lean_file": self.lean_file,
            "statement_check": self.statement_check.to_dict() if self.statement_check else None,
            "axiom_audit": self.axiom_audit.to_dict() if self.axiom_audit else None,
            "repairs_applied": [r.to_dict() for r in self.repairs_applied],
            "obligations": [o.to_dict() for o in self.ir.obligations] if self.ir else [],
            "diagnostics": [d.to_dict() for d in self.diagnostics],
            "source_map": self.source_map.to_dict(),
        }


def _find_node(nodes: list[IRNode], node_id: str) -> IRNode | None:
    from .ir import CaseSplitNode, InductionNode

    for n in nodes:
        if n.node_id == node_id:
            return n
        if isinstance(n, CaseSplitNode):
            found = _find_node(n.then_nodes, node_id) or _find_node(n.else_nodes, node_id)
            if found:
                return found
        elif isinstance(n, InductionNode):
            found = _find_node(n.base_nodes, node_id) or _find_node(n.step_nodes, node_id)
            if found:
                return found
    return None


class MorphCompiler:
    """Main driver coordinating frontends, passes, Lean emission, verification, and bounded local repair."""

    def __init__(
        self,
        repo_root: Path | None = None,
        profile: str | None = None,
        *,
        enable_lambek_discourse: bool = True,
        enable_attribute_constraints: bool = True,
        enable_proof_sharing: bool = True,
        enable_context_scheduling: bool = True,
        enable_frontend_cert: bool = True,
        enable_verified_forward_bridge: bool = True,
    ) -> None:
        self.repo_root = (repo_root or Path.cwd()).resolve()
        self.registry = TheoremRegistry(self.repo_root, profile=profile)
        self.env_info = self.registry.env_info
        self.enable_lambek_discourse = enable_lambek_discourse
        self.enable_attribute_constraints = enable_attribute_constraints
        self.enable_proof_sharing = enable_proof_sharing
        self.enable_context_scheduling = enable_context_scheduling
        self.enable_frontend_cert = enable_frontend_cert
        self.enable_verified_forward_bridge = enable_verified_forward_bridge
        self._last_discourse_report: DiscourseAnalysisReport | None = None

    def parse_statement(
        self,
        source: str,
        frontend: str = "tex",
        filename: str = "<statement>",
    ) -> tuple[TheoremAST | None, list[Diagnostic]]:
        if frontend == "tex":
            res = parse_tex_statement(source, filename=filename)
            return res.theorem, res.diagnostics
        if frontend == "python":
            res = parse_python_proof(source, filename=filename)
            return res.theorem, res.diagnostics
        if frontend == "discourse":
            if self.enable_lambek_discourse:
                drep = parse_rich_discourse(source, filename=filename)
                self._last_discourse_report = drep
                if drep.ok:
                    return drep.theorem, drep.diagnostics
                # Preserve strict errors (ambiguity, discharged hyp, unresolved anaphor)
                strict_codes = {
                    "QUANTIFIER_SCOPE_AMBIGUITY",
                    "AMBIGUOUS_PARSE",
                    "DISCHARGED_HYPOTHESIS_REFERENCE",
                    "UNRESOLVED_ANAPHOR",
                }
                if any(d.code in strict_codes for d in drep.diagnostics):
                    return None, drep.diagnostics
                # Fallback to legacy controlled discourse parser for any  syntax edge case
                res_leg = parse_discourse(source, filename=filename)
                if res_leg.theorem is not None:
                    return res_leg.theorem, res_leg.diagnostics
                return drep.theorem, drep.diagnostics
            res = parse_discourse(source, filename=filename)
            self._last_discourse_report = None
            return res.theorem, res.diagnostics
        return None, [
            Diagnostic(
                code="UNKNOWN_FRONTEND",
                severity=DiagnosticSeverity.ERROR,
                message=f"Unsupported frontend `{frontend}`.",
            )
        ]

    def detect_frontend(self, filename: str, explicit: str | None = None) -> str:
        if explicit:
            return explicit
        lower = filename.lower()
        if lower.endswith(".py"):
            return "python"
        if lower.endswith(".tex"):
            return "tex"
        if lower.endswith(".md") or lower.endswith(".morph") or lower.endswith(".txt"):
            return "discourse"
        return "python"

    def compile_and_verify(
        self,
        proof_source: str,
        proof_frontend: str = "python",
        proof_filename: str = "<proof>",
        statement_source: str | None = None,
        statement_frontend: str = "tex",
        statement_filename: str = "<statement>",
        verify: bool = True,
        out_lean_path: Path | None = None,
        max_local_repairs: int = 2,
    ) -> CompilationResult:
        diagnostics: list[Diagnostic] = []
        trust = TrustStages()

        # 0. Security & raw-Lean-injection boundary scan
        sec_diags = scan_source_security(proof_source, proof_frontend, proof_filename)
        if statement_source is not None:
            sec_diags.extend(scan_source_security(statement_source, statement_frontend, statement_filename))
        if sec_diags:
            diagnostics.extend(sec_diags)
            return CompilationResult(
                status=ProofStatus.OPEN,
                theorem_name="unknown",
                frontend=proof_frontend,
                profile=self.registry.profile,
                diagnostics=diagnostics,
                trust_stages=trust,
            )

        # 0b. Production checked forward translation boundary (`MorphForwardWire.lean`).
        # For inputs in the certified executable fragment, replaces unverified Python
        # lowering/emission with Lean's verified executable on independently decoded
        # source wire, then independently kernel-verifies the emitted Lean 4 theorem.
        bridge_receipt: ForwardTranslationReceipt | None = None
        if verify and self.enable_verified_forward_bridge:
            bridge_receipt = try_verified_forward_translation(
                proof_source,
                proof_frontend,
                self.repo_root,
                statement_source=statement_source,
                timeout=45,
            )
            if bridge_receipt.certified and bridge_receipt.emitted_lean4:
                thm_short = bridge_receipt.decl_name.split(".")[-1] if bridge_receipt.decl_name else "verified_theorem"
                verification_timeout = 120 if self.registry.profile == "lean-mathlib" else 45
                ver_res = verify_lean_code(
                    bridge_receipt.emitted_lean4,
                    thm_short,
                    SourceMap(),
                    self.env_info.workspace_dir,
                    out_path=out_lean_path,
                    timeout_seconds=verification_timeout,
                )
                diagnostics.extend(ver_res.diagnostics)
                clean_kernel = bool(
                    ver_res.succeeded and ver_res.axiom_audit and ver_res.axiom_audit.clean
                )
                trust.source_validated = True
                trust.ir_validated = True
                trust.target_elaborated = ver_res.target_elaborated
                trust.kernel_verified = clean_kernel
                trust.semantically_certified = clean_kernel
                stmt_check_v = StatementCheckResult(
                    preserved=clean_kernel,
                    statement_hash=bridge_receipt.wire_sha256,
                    proof_hash=bridge_receipt.wire_sha256,
                    equivalence_certified=clean_kernel,
                    independent_audit_passed=clean_kernel,
                    elaborated_lean_type=ver_res.elaborated_type,
                )
                return CompilationResult(
                    status=ProofStatus.PROVED if clean_kernel else ProofStatus.OPEN,
                    theorem_name=thm_short,
                    frontend=proof_frontend,
                    profile=self.registry.profile,
                    lean_code=bridge_receipt.emitted_lean4,
                    diagnostics=diagnostics,
                    statement_check=stmt_check_v,
                    axiom_audit=ver_res.axiom_audit,
                    trust_stages=trust,
                    lean_file=ver_res.lean_file,
                    translation_boundary=(
                        BOUNDARY_VERIFIED_LEAN if clean_kernel else "verified_lean_executable_kernel_failed"
                    ),
                    verified_translation_boundary=bridge_receipt,
                )

        # 1. Parse optional theorem statement (e.g., TeX)
        stmt_ast: TheoremAST | None = None
        if statement_source is not None:
            stmt_ast, stmt_diags = self.parse_statement(
                statement_source, frontend=statement_frontend, filename=statement_filename
            )
            diagnostics.extend(stmt_diags)
            if stmt_ast is None:
                return CompilationResult(
                    status=ProofStatus.OPEN,
                    theorem_name="unknown",
                    frontend=proof_frontend,
                    profile=self.registry.profile,
                    diagnostics=diagnostics,
                    trust_stages=trust,
                )

        # 2. Parse proof source (Python, Discourse, or TeX)
        self._last_discourse_report = None
        proof_ast, proof_diags = self.parse_statement(
            proof_source, frontend=proof_frontend, filename=proof_filename
        )
        discourse_rep = self._last_discourse_report
        diagnostics.extend(proof_diags)
        if proof_ast is None:
            status = (
                ProofStatus.TESTED
                if any(d.code == "NUMERICAL_TESTING_NOT_PROOF" for d in diagnostics)
                else ProofStatus.OPEN
            )
            return CompilationResult(
                status=status,
                theorem_name="unknown",
                frontend=proof_frontend,
                profile=self.registry.profile,
                diagnostics=diagnostics,
                trust_stages=trust,
                discourse_report=discourse_rep,
            )

        # Validate theorem & binder identifiers against injection
        id_err = validate_identifier(proof_ast.name, role="theorem name", span=proof_ast.span)
        if id_err:
            diagnostics.append(id_err)
            return CompilationResult(
                status=ProofStatus.OPEN,
                theorem_name=proof_ast.name,
                frontend=proof_frontend,
                profile=self.registry.profile,
                diagnostics=diagnostics,
                trust_stages=trust,
            )
        for b in proof_ast.binders:
            berr = validate_identifier(b.name, role="binder", span=b.span)
            if berr:
                diagnostics.append(berr)
                return CompilationResult(
                    status=ProofStatus.OPEN,
                    theorem_name=proof_ast.name,
                    frontend=proof_frontend,
                    profile=self.registry.profile,
                    diagnostics=diagnostics,
                    trust_stages=trust,
                )

        trust.source_validated = True

        # 3. Lower AST -> Normalized Typed Proof IR
        ir = lower_ast_to_ir(proof_ast)
        status = ProofStatus.PARSED

        # 4. Statement Preservation Check against external statement (e.g., TeX)
        stmt_check = verify_statement_preservation(ir, stmt_ast, profile=self.registry.profile)
        if not stmt_check.preserved:
            for disc in stmt_check.discrepancies:
                diagnostics.append(
                    Diagnostic(
                        code="STATEMENT_MISMATCH",
                        severity=DiagnosticSeverity.ERROR,
                        message=f"Statement preservation check failed: {disc}",
                        span=ir.span,
                        repair_hint="Ensure binders, assumptions, quantifiers, and conclusion match the original theorem statement exactly.",
                    )
                )
            return CompilationResult(
                status=ProofStatus.OPEN,
                theorem_name=ir.theorem_name,
                frontend=proof_frontend,
                profile=self.registry.profile,
                ir=ir,
                ir_text=print_ir(ir),
                diagnostics=diagnostics,
                statement_check=stmt_check,
                trust_stages=trust,
            )

        # 5. Bidirectional Type Checking & Obligation Detection
        tc_res = typecheck_ir(ir, self.registry)
        diagnostics.extend(tc_res.diagnostics)
        if not tc_res.ok:
            return CompilationResult(
                status=ProofStatus.OPEN,
                theorem_name=ir.theorem_name,
                frontend=proof_frontend,
                profile=self.registry.profile,
                ir=ir,
                ir_text=print_ir(ir),
                diagnostics=diagnostics,
                statement_check=stmt_check,
                trust_stages=trust,
            )
        status = ProofStatus.TYPED

        # 5b. Adversarial Semantic Hazard Audit (Nat sub, Int div, shadowing, inconsistent assumptions)
        sem_audit = run_ir_semantic_audit(ir)
        stmt_check.hazards.extend(sem_audit.hazards)
        diagnostics.extend(sem_audit.diagnostics)
        if not sem_audit.ok:
            return CompilationResult(
                status=ProofStatus.OPEN,
                theorem_name=ir.theorem_name,
                frontend=proof_frontend,
                profile=self.registry.profile,
                ir=ir,
                ir_text=print_ir(ir),
                diagnostics=diagnostics,
                statement_check=stmt_check,
                trust_stages=trust,
            )

        # 5c.  Attribute Grammar & Semantic Constraint Propagation
        attr_eval: AttributeEvalResult | None = None
        if self.enable_attribute_constraints:
            attr_eval = evaluate_ir_attributes(ir, strict_division=True)
            diagnostics.extend(attr_eval.diagnostics)
            if not attr_eval.ok:
                return CompilationResult(
                    status=ProofStatus.OPEN,
                    theorem_name=ir.theorem_name,
                    frontend=proof_frontend,
                    profile=self.registry.profile,
                    ir=ir,
                    ir_text=print_ir(ir),
                    diagnostics=diagnostics,
                    statement_check=stmt_check,
                    trust_stages=trust,
                    discourse_report=discourse_rep,
                    attribute_eval=attr_eval,
                )

        # 6. Scoped Dependency Analysis & Topological Scheduling
        dep_res = analyze_and_schedule(ir)
        diagnostics.extend(dep_res.diagnostics)
        if not dep_res.ok:
            return CompilationResult(
                status=ProofStatus.OPEN,
                theorem_name=ir.theorem_name,
                frontend=proof_frontend,
                profile=self.registry.profile,
                ir=ir,
                ir_text=print_ir(ir),
                diagnostics=diagnostics,
                statement_check=stmt_check,
                trust_stages=trust,
                discourse_report=discourse_rep,
                attribute_eval=attr_eval,
            )

        # 6a.  Common Subproof Sharing (Proof DAG Compression) & Context-Pressure Scheduling
        dag_stats: DAGCompressionStats | None = None
        if self.enable_proof_sharing:
            dag_stats = compress_proof_dag(ir)

        sched_stats: ContextSchedulingStats | None = None
        if self.enable_context_scheduling:
            sched_stats = schedule_for_context_pressure(ir)

        # 6b.  Binding-Aware De Bruijn Frontend Transducer Certificate
        fe_cert: FrontendTransducerCertificate | None = None
        if self.enable_frontend_cert:
            fe_cert = build_frontend_transducer_certificate(proof_source, proof_ast, ir)

        has_obligations = len(ir.obligations) > 0
        if not has_obligations:
            trust.ir_validated = True

        # 6b. Build Certified Translation Validation certificate & independent P ↔ Q oracle statement
        cert_source_ast = stmt_ast if stmt_ast is not None else proof_ast
        cert_bundle = build_translation_certificate(cert_source_ast, ir)
        matrix_bundle = build_matrix_translation_certificate(cert_source_ast, ir)
        oracle_stmt: str | None = None
        if not any(isinstance(b.ty, SubspaceType) for b in ir.binders):
            try:
                oracle_stmt = render_independent_source_statement(
                    cert_source_ast,
                    profile=self.registry.profile,
                    uses_real=ir.uses_real,
                )
            except Exception:
                oracle_stmt = None

        # 7. Emit Lean 4 source + SourceMap + Translation Certificate + Independent P ↔ Q theorem
        emitted: EmittedLean = emit_lean(
            ir,
            self.registry,
            source_text=proof_source,
            cert_bundle=cert_bundle,
            matrix_bundle=matrix_bundle,
            oracle_statement=oracle_stmt,
        )
        if out_lean_path is not None and not verify:
            out_lean_path.parent.mkdir(parents=True, exist_ok=True)
            out_lean_path.write_text(emitted.code, encoding="utf-8")

        complexity_prof = compute_proof_complexity(ir, source_text=proof_source, lean_text=emitted.code)

        if not verify:
            return CompilationResult(
                status=ProofStatus.CONDITIONAL if has_obligations else ProofStatus.TYPED,
                theorem_name=ir.theorem_name,
                frontend=proof_frontend,
                profile=self.registry.profile,
                ir=ir,
                ir_text=print_ir(ir),
                lean_code=emitted.code,
                source_map=emitted.source_map,
                diagnostics=diagnostics,
                statement_check=stmt_check,
                trust_stages=trust,
                lean_file=str(out_lean_path) if out_lean_path else None,
                discourse_report=discourse_rep,
                attribute_eval=attr_eval,
                frontend_cert=fe_cert,
                dag_compression=dag_stats,
                context_scheduling=sched_stats,
                complexity_profile=complexity_prof,
            )

        if has_obligations:
            return CompilationResult(
                status=ProofStatus.OPEN,
                theorem_name=ir.theorem_name,
                frontend=proof_frontend,
                profile=self.registry.profile,
                ir=ir,
                ir_text=print_ir(ir),
                lean_code=emitted.code,
                source_map=emitted.source_map,
                diagnostics=diagnostics,
                statement_check=stmt_check,
                trust_stages=trust,
            )

        # 8. Invoke actual Lean 4 compiler + bounded local repair loop
        # The process deadline includes Lake startup and loading Mathlib oleans.
        # Keep Lean's own elaboration limits and the verification gates intact.
        verification_timeout = 120 if self.registry.profile == "lean-mathlib" else 45
        repairs: list[LocalRepairAction] = []
        ver_res: VerificationResult = verify_lean_code(
            emitted.code,
            ir.theorem_name,
            emitted.source_map,
            self.env_info.workspace_dir,
            out_path=out_lean_path,
            timeout_seconds=verification_timeout,
        )

        attempt = 0
        while not ver_res.succeeded and attempt < max_local_repairs:
            repaired = self._attempt_local_repair(ir, ver_res.diagnostics, repairs)
            if not repaired:
                break
            attempt += 1
            emitted = emit_lean(
                ir,
                self.registry,
                source_text=proof_source,
                cert_bundle=cert_bundle,
                oracle_statement=oracle_stmt,
            )
            ver_res = verify_lean_code(
                emitted.code,
                ir.theorem_name,
                emitted.source_map,
                self.env_info.workspace_dir,
                out_path=out_lean_path,
                timeout_seconds=verification_timeout,
            )

        diagnostics.extend(ver_res.diagnostics)

        # 9. Independent Elaborated Lean Statement Audit & 5-Stage Trust Assignment
        trust.target_elaborated = ver_res.target_elaborated
        trust.kernel_verified = bool(
            ver_res.succeeded and ver_res.axiom_audit and ver_res.axiom_audit.clean
        )

        stmt_check.elaborated_lean_type = ver_res.elaborated_type
        if ver_res.succeeded and (
            cert_bundle.supported or matrix_bundle.supported or oracle_stmt is not None
        ):
            stmt_check.equivalence_certified = True
        if ver_res.elaborated_type:
            ind_ok, ind_discs = audit_elaborated_lean_type(ver_res.elaborated_type, ir)
            stmt_check.independent_audit_passed = ind_ok
            if not ind_ok:
                stmt_check.preserved = False
                stmt_check.discrepancies.extend(ind_discs)
                for disc in ind_discs:
                    diagnostics.append(
                        Diagnostic(
                            code="ELABORATED_STATEMENT_AUDIT_FAILED",
                            severity=DiagnosticSeverity.ERROR,
                            message=f"Independent elaborated Lean statement audit failed: {disc}",
                        )
                    )

        trust.semantically_certified = bool(
            trust.source_validated
            and trust.ir_validated
            and trust.target_elaborated
            and trust.kernel_verified
            and stmt_check.preserved
            and stmt_check.independent_audit_passed
        )

        final_status = ProofStatus.PROVED if trust.semantically_certified else ProofStatus.OPEN

        complexity_prof = compute_proof_complexity(ir, source_text=proof_source, lean_text=emitted.code)

        return CompilationResult(
            status=final_status,
            theorem_name=ir.theorem_name,
            frontend=proof_frontend,
            profile=self.registry.profile,
            ir=ir,
            ir_text=print_ir(ir),
            lean_code=emitted.code,
            source_map=emitted.source_map,
            diagnostics=diagnostics,
            statement_check=stmt_check,
            axiom_audit=ver_res.axiom_audit,
            trust_stages=trust,
            translation_certificate=cert_bundle,
            matrix_certificate=matrix_bundle,
            repairs_applied=repairs,
            lean_file=ver_res.lean_file,
            discourse_report=discourse_rep,
            attribute_eval=attr_eval,
            frontend_cert=fe_cert,
            dag_compression=dag_stats,
            context_scheduling=sched_stats,
            complexity_profile=complexity_prof,
            translation_boundary=BOUNDARY_UNVERIFIED_PYTHON,
            verified_translation_boundary=bridge_receipt,
        )

    def _attempt_local_repair(
        self,
        ir: ProofIR,
        ver_diags: list[Diagnostic],
        repairs_log: list[LocalRepairAction],
    ) -> bool:
        """Attempt targeted local tactic/rule repair on a single failing IR node."""
        fallback_chain = {
            "omega": "grind" if self.registry.profile != "lean-mathlib" else "nlinarith",
            "simp": "grind" if self.registry.profile != "lean-mathlib" else "nlinarith",
            "decide": "grind" if self.registry.profile != "lean-mathlib" else "norm_num",
            "auto": "simp",
        }
        for d in ver_diags:
            if d.severity != DiagnosticSeverity.ERROR or not d.ir_node_id:
                continue
            node = _find_node(ir.nodes, d.ir_node_id)
            if isinstance(node, HaveNode):
                if node.theorem_ref is not None:
                    continue
                nxt = fallback_chain.get(node.rule)
                if nxt is None and node.goal_class == "linear_nat_int":
                    nxt = "grind"
                if nxt is not None and nxt != node.rule:
                    prev = node.rule
                    node.rule = nxt
                    repairs_log.append(
                        LocalRepairAction(
                            ir_node_id=node.node_id,
                            previous_rule=prev,
                            new_rule=nxt,
                            reason=f"Local repair after Lean error: {d.code}",
                        )
                    )
                    return True
        return False
