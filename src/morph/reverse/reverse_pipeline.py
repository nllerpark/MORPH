"""End-to-End Deterministic Reverse Compilation Pipeline (`MorphReverseCompiler`).

Strictly LLM-independent deterministic path:
  Verified Lean 4 Environment (`Lean.Environment` / `Lean.ConstantInfo` / `Lean.Expr`)
    -> Reverse Mathematical Semantics (`D_Lean` into shared MORPH AST / Typed IR)
    -> Independent De Bruijn & Forward Semantic Check
    -> Curry-Howard Scoped Proof-Term & Tactic Certificate Decompilation
    -> Certified Exposition Compression (optional, scope-preserving)
    -> Reverse Lambek/Montague/DRS Controlled Discourse & Prose Generation
    -> Mathematical TeX & Markdown Emission (Levels 1–6)
    -> PRISM Exposition Sufficiency & Vector Representation Complexity Audit
    -> Optional True Round-Trip Lean 4 Kernel Verification (`roundtrip=True`)
"""

from __future__ import annotations

import hashlib
import json
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from ..ast_nodes import format_prop
from ..diagnostics import ProofStatus
from ..exposition.document_builder import ProjectDocumentResult, build_project_document
from ..exposition.exposition_metrics import PRISMExpositionAudit, audit_exposition_prism
from ..exposition.markdown_emitter import emit_exposition_markdown
from ..exposition.proof_compression import CompressionResult, compress_derivation
from ..exposition.synchronization import SyncChangeReport, build_sync_manifest, compare_manifests, extract_manifest_from_document
from ..exposition.tex_emitter import emit_exposition_tex
from ..linguistics.compositional_semantics import semantic_normal_form
from ..linguistics.discourse_context import parse_rich_discourse
from ..linguistics.discourse_generation import GeneratedDiscourse, generate_discourse_from_derivation
from ..pipeline import MorphCompiler
from ..semantics.tree_transducer import prop_to_debruijn, transduce_db_prop
from .expression_decoder import DecodedStatement, decode_lean_declaration
from .lean_environment import (
    AmbiguousDeclarationError,
    ExtractedDeclaration,
    discover_declarations_in_lean_source,
    extract_declarations,
    resolve_theorem_names,
)
from .proof_term_decoder import ScopedDerivation, decompile_proof_term
from .status import ReconstructionKind, ReverseStatus, ReverseTrustLedger


@dataclass
class ReverseCompilationResult:
    """Complete deterministic output of MORPH  reverse compilation for one declaration."""

    extracted: ExtractedDeclaration
    decoded: DecodedStatement
    derivation: ScopedDerivation
    compressed_derivation: ScopedDerivation
    compression: CompressionResult | None
    discourse: GeneratedDiscourse
    tex_output: str
    markdown_output: str
    trust: ReverseTrustLedger
    prism_audit: PRISMExpositionAudit
    sync_manifest: dict[str, Any]
    debruijn_hash: str
    montague_digest: str
    level: str
    roundtrip_status: str | None = None
    kernel_certificate_receipts: list[dict[str, Any]] = field(default_factory=list)
    serialized_wire_certificate: dict[str, Any] | None = None
    elapsed_s: float = 0.0

    def to_dict(self) -> dict[str, Any]:
        return {
            "declaration": self.extracted.name,
            "level": self.level,
            "status": self.trust.highest_status().value,
            "trust": self.trust.to_dict(),
            "debruijn_hash": self.debruijn_hash,
            "montague_digest": self.montague_digest,
            "roundtrip_status": self.roundtrip_status,
            "kernel_certificate_receipts": list(self.kernel_certificate_receipts),
            "serialized_wire_certificate": self.serialized_wire_certificate,
            "elapsed_s": round(self.elapsed_s, 3),
            "extracted": self.extracted.to_dict(),
            "decoded": self.decoded.to_dict(),
            "derivation": self.derivation.to_dict(),
            "compression": self.compression.to_dict() if self.compression else None,
            "discourse": self.discourse.to_dict(),
            "prism_audit": self.prism_audit.to_dict(),
            "sync_manifest": dict(self.sync_manifest),
        }


def _compute_decoded_debruijn_hash(decoded: DecodedStatement) -> str:
    if decoded.conclusion is None:
        return ""
    binder_names = tuple(reversed([b.name for b in decoded.binders]))
    payload = {
        "binder_types": [b.ty.render_ir() for b in decoded.binders],
        "typeclasses": [tc.render_ir() for tc in decoded.typeclass_constraints],
        "assumptions": [transduce_db_prop(prop_to_debruijn(a.prop, binder_names)).to_dict() for a in decoded.assumptions],
        "conclusion": transduce_db_prop(prop_to_debruijn(decoded.conclusion, binder_names)).to_dict(),
    }
    return hashlib.sha256(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()[:24]


def _has_certification_fragment_hazard(decoded: DecodedStatement) -> bool:
    return any(
        hazard in decoded.semantic_hazards
        for hazard in (
            "NAT_CARD_OUTSIDE_CERT_FRAGMENT",
            "FINTYPE_CARD_OUTSIDE_CERT_FRAGMENT",
            "TENSOR_PRODUCT_TMUL_OUTSIDE_CERT_FRAGMENT",
            "LINEAR_MAP_RTENSOR_OUTSIDE_CERT_FRAGMENT",
            "TYPED_MAP_APPLICATION_OUTSIDE_CERT_FRAGMENT",
            "IDEAL_SPAN_OUTSIDE_CERT_FRAGMENT",
            "UNINTERPRETED_LEAN_EXPR_OUTSIDE_SEMANTIC_MODEL",
        )
    )


class MorphReverseCompiler:
    """Deterministic, LLM-independent reverse proof compiler built on shared MORPH semantics."""

    def __init__(
        self,
        repo_root: Path | None = None,
        profile: str = "lean-core",
        *,
        enable_compression: bool = True,
        enable_discourse_drs: bool = True,
        enable_prism_audit: bool = True,
        enable_serialized_wire_cert: bool = True,
        enable_proof_normalization: bool = True,
        structured_statement_replay: bool = False,
    ) -> None:
        self.repo_root = (repo_root or Path.cwd()).resolve()
        self.profile = profile
        self.enable_compression = enable_compression
        self.enable_discourse_drs = enable_discourse_drs
        self.enable_prism_audit = enable_prism_audit
        self.enable_serialized_wire_cert = enable_serialized_wire_cert
        self.enable_proof_normalization = enable_proof_normalization
        self.structured_statement_replay = structured_statement_replay

    def decompile_extracted(
        self,
        extracted: ExtractedDeclaration,
        *,
        level: str = "exposition",
        roundtrip: bool = False,
        kernel_workspace: Path | None = None,
        kernel_bundle: list[ExtractedDeclaration] | None = None,
    ) -> ReverseCompilationResult:
        """Decompile an already-extracted `ExtractedDeclaration` deterministically."""
        t0 = time.perf_counter()
        trust = ReverseTrustLedger()

        if extracted.ok:
            trust.lean_kernel_verified = extracted.clean_axioms
            trust.clean_axioms = extracted.clean_axioms
            trust.statement_extracted = True
            trust.proof_term_extracted = extracted.has_value

        # 1. Reverse Mathematical Semantics `D_Lean`
        decoded = decode_lean_declaration(extracted)
        trust.opaque_terms = list(decoded.opaque_terms)

        # 2. Independent semantic hashes (De Bruijn + Montague normal form)
        db_hash = _compute_decoded_debruijn_hash(decoded)
        montague_dig = ""
        if decoded.conclusion is not None:
            _, montague_dig = semantic_normal_form(decoded.conclusion)
            if decoded.fully_decoded and not _has_certification_fragment_hazard(decoded):
                trust.statement_semantically_certified = True

        # 3. Curry–Howard Proof-Term & Tactic Certificate Decompilation
        derivation = decompile_proof_term(extracted, decoded)
        if derivation.steps:
            trust.derivation_reconstructed = True
            if (
                trust.clean_axioms
                and decoded.fully_decoded
                and not _has_certification_fragment_hazard(decoded)
                and derivation.primary_kind in (
                    ReconstructionKind.EXACT_TRACE_RECONSTRUCTION,
                    ReconstructionKind.CERTIFIED_ALTERNATIVE_DERIVATION,
                    ReconstructionKind.COMPUTATIONAL_CERTIFICATE,
                )
            ):
                trust.derivation_certified = True

        # 4. Certified Exposition Compression (for Level 4 `exposition` or when enabled)
        comp_res: CompressionResult | None = None
        active_deriv = derivation
        if self.enable_compression and level in ("exposition", "project"):
            comp_res = compress_derivation(derivation)
            active_deriv = comp_res.compressed

        # 5. Reverse Discourse Generation (Lambek/Montague/DRS)
        discourse = generate_discourse_from_derivation(decoded, active_deriv)
        if discourse.controlled_discourse:
            trust.controlled_discourse_generated = True
        # an incomplete justification never
        # collapses into a silent success — the gap is recorded as an explicit
        # unresolved obligation in the trust ledger.
        if not discourse.justification_complete:
            trust.unresolved_obligations.append("DERIVATION_NOT_EXPRESSED_IN_DISCOURSE")
            trust.unresolved_obligations.extend(f"DERIVATION_NOTE: {n}" for n in discourse.discourse_notes)

        # 6. Independent Forward Re-Parse Verification of Generated Controlled Discourse!
        #    (Non-circular: parses generated controlled discourse with  Lambek+DRT parser
        #     and compares alpha-invariant De Bruijn statement hash against decoded Lean statement!)
        if decoded.fully_decoded and decoded.conclusion is not None and not decoded.type_params:
            re_parsed = parse_rich_discourse(discourse.controlled_discourse)
            if re_parsed.ok and re_parsed.theorem is not None:
                rt_thm = re_parsed.theorem
                rt_dec = DecodedStatement(
                    theorem_name=rt_thm.name,
                    binders=list(rt_thm.binders),
                    typeclass_constraints=list(decoded.typeclass_constraints),
                    assumptions=list(rt_thm.assumptions),
                    conclusion=rt_thm.conclusion,
                )
                if _compute_decoded_debruijn_hash(rt_dec) == db_hash:
                    trust.exposition_semantically_certified = True

        # 7. Optional True Round-Trip Verification through Forward MORPH + Lean 4 Kernel!
        rt_status: str | None = None
        certificate_receipts: list[dict[str, Any]] = []
        if roundtrip and kernel_workspace is not None:
            from .kernel_certificate import reconstruct_and_kernel_check, validate_kernel_receipt

            certificate = reconstruct_and_kernel_check(
                kernel_workspace,
                extracted,
                bundle=kernel_bundle,
                **({"structured_statement": True} if self.structured_statement_replay else {}),
            )
            rt_status = "KERNEL_RECONSTRUCTION_FAILED"
            if certificate.succeeded:
                valid_receipts = [r for r in certificate.receipts if validate_kernel_receipt(r)]
                certificate_receipts = [r.to_dict() for r in valid_receipts]
                target_receipt = next(
                    (r for r in valid_receipts if r.declaration == extracted.name), None
                )
                if target_receipt is not None:
                    rt_status = "KERNEL_RECONSTRUCTION_VERIFIED"
                    trust.statement_semantically_certified = True
                    trust.derivation_certified = True
                    trust.round_trip_verified = True
                    if not self.structured_statement_replay:
                        trust.exposition_semantically_certified = True
            if not certificate.succeeded:
                trust.unresolved_obligations.append(
                    "KERNEL_CERTIFICATE_REJECTED: " + "; ".join(certificate.errors)
                )
        elif roundtrip and trust.controlled_discourse_generated and decoded.fully_decoded and not decoded.type_params:
            fwd = MorphCompiler(self.repo_root, profile=self.profile)
            fwd_res = fwd.compile_and_verify(
                proof_source=discourse.controlled_discourse,
                proof_frontend="discourse",
                verify=True,
            )
            rt_status = fwd_res.status.value
            if fwd_res.status == ProofStatus.PROVED and fwd_res.trust_stages.semantically_certified:
                trust.round_trip_verified = True
                trust.exposition_semantically_certified = True

        # 7b. Production Serialized Wire Certification (`MorphSerializedWire.lean`)
        #     For declarations whose extracted value expression lies in the closed
        #     Nat/Fin/Pi fragment, independently check canonical wire JSON via
        #     `MorphSerializedWire.certifyClosedWireWithBinding` (backed by
        #     `certificate_source_semantics`). Outside that fragment, record
        #     `applicable=False` honestly without claiming wire certification.
        wire_cert_dict: dict[str, Any] | None = None
        if self.enable_serialized_wire_cert and extracted.value_expr is not None:
            from .dependent_nat_bridge import (
                certify_serialized_wire_in_lean,
                extract_closed_syntax_node,
            )

            normalized = extracted.normalized_value_expr if self.enable_proof_normalization and extracted.clean_axioms else None
            syntax_node = extract_closed_syntax_node(normalized or extracted.value_expr)
            if syntax_node is not None:
                wire_receipt = certify_serialized_wire_in_lean(syntax_node, self.repo_root)
                wire_cert_dict = wire_receipt.to_dict()
                if normalized is not None:
                    wire_cert_dict["normalization"] = "lean_meta_checked_defeq"
                    wire_cert_dict["original_proof_digest"] = extracted.proof_digest
                    wire_cert_dict["certificate_scope"] = "normalized_wire"
                if wire_receipt.applicable and not wire_receipt.accepted:
                    trust.unresolved_obligations.append(
                        f"SERIALIZED_WIRE_CERTIFICATE_REJECTED: {wire_receipt.reason}"
                    )
            else:
                wire_cert_dict = {
                    "applicable": False,
                    "accepted": False,
                    "reason": "value_expr_outside_reifiable_syntax",
                }

        # 8. Build Sync Provenance Manifest & Render TeX + Markdown
        manifest = build_sync_manifest(
            declaration=extracted.name,
            profile=extracted.profile,
            toolchain=extracted.toolchain,
            statement_digest=extracted.statement_digest,
            debruijn_hash=db_hash,
            proof_digest=extracted.proof_digest,
            dependency_digest=extracted.dependency_digest,
            axioms=extracted.axioms,
            assumptions=[format_prop(a.prop) for a in decoded.assumptions],
            conclusion_str=format_prop(decoded.conclusion) if decoded.conclusion else extracted.type_pp,
            status=trust.highest_status().value,
            source_file=extracted.source_file,
            module_imports=extracted.module_imports,
        )
        if certificate_receipts:
            manifest["kernel_certificate_receipts"] = certificate_receipts
        if wire_cert_dict is not None:
            manifest["serialized_wire_certificate"] = wire_cert_dict

        tex_out = emit_exposition_tex(
            extracted, decoded, active_deriv, discourse, trust, level=level, sync_manifest=manifest
        )
        md_out = emit_exposition_markdown(
            extracted, decoded, active_deriv, discourse, trust, level=level, sync_manifest=manifest
        )

        # 9. PRISM Exposition Information Audit & Human Representation Complexity
        prism_audit = audit_exposition_prism(extracted, decoded, active_deriv, tex_out)

        return ReverseCompilationResult(
            extracted=extracted,
            decoded=decoded,
            derivation=derivation,
            compressed_derivation=active_deriv,
            compression=comp_res,
            discourse=discourse,
            tex_output=tex_out,
            markdown_output=md_out,
            trust=trust,
            prism_audit=prism_audit,
            sync_manifest=manifest,
            debruijn_hash=db_hash,
            montague_digest=montague_dig,
            level=level,
            roundtrip_status=rt_status,
            kernel_certificate_receipts=certificate_receipts,
            serialized_wire_certificate=wire_cert_dict,
            elapsed_s=time.perf_counter() - t0,
        )

    def decompile_lean_file(
        self,
        lean_file: Path,
        *,
        theorem_names: list[str] | None = None,
        level: str = "exposition",
        roundtrip: bool = False,
        imports: list[str] | None = None,
    ) -> list[ReverseCompilationResult]:
        """Extract & deterministically decompile one or more declarations from a `.lean` file."""
        src = lean_file.read_text(encoding="utf-8")
        available = discover_declarations_in_lean_source(src)
        names = resolve_theorem_names(theorem_names, available) if theorem_names else available
        extracted_list = extract_declarations(
            names,
            self.repo_root,
            profile=self.profile,
            imports=imports,
            lean_source=src,
            source_file=str(lean_file),
        )
        return [self.decompile_extracted(ex, level=level, roundtrip=roundtrip) for ex in extracted_list]

    def decompile_module_theorems(
        self,
        module: str,
        theorem_names: list[str],
        *,
        level: str = "exposition",
        roundtrip: bool = False,
    ) -> list[ReverseCompilationResult]:
        """Extract & deterministically decompile verified declarations directly from a compiled Lean/Mathlib module."""
        extracted_list = extract_declarations(
            theorem_names,
            self.repo_root,
            profile=self.profile,
            imports=[module],
        )
        return [self.decompile_extracted(ex, level=level, roundtrip=roundtrip) for ex in extracted_list]

    def generate_project_document(
        self,
        lean_file: Path | None = None,
        *,
        module: str | None = None,
        theorem_names: list[str] | None = None,
        root_theorem: str | None = None,
        title: str = "MORPH Verified Mathematical Exposition",
        level: str = "exposition",
    ) -> ProjectDocumentResult:
        """Level 6 project-level mathematical document generator."""
        if lean_file is not None:
            items = self.decompile_lean_file(lean_file, theorem_names=theorem_names, level=level)
        elif module is not None and theorem_names:
            items = self.decompile_module_theorems(module, theorem_names, level=level)
        else:
            items = []
        return build_project_document(items, title=title, root_theorem=root_theorem)

    def sync_document(self, doc_path: Path, lean_file: Path | None = None) -> SyncChangeReport:
        """Check whether an existing TeX/Markdown exposition is synchronized with its Lean declaration."""
        text = doc_path.read_text(encoding="utf-8")
        recorded = extract_manifest_from_document(text)
        if recorded is None:
            return SyncChangeReport(
                declaration="unknown",
                stale=True,
                classification="UNKNOWN",
                details=["No embedded MORPH_SYNC_MANIFEST found in document."],
            )
        decl = str(recorded.get("declaration", ""))
        src_path = lean_file or (Path(recorded["source_file"]) if recorded.get("source_file") else None)
        if src_path is not None and src_path.exists():
            fresh = self.decompile_lean_file(src_path, theorem_names=[decl], level="statement")[0]
        else:
            mods = list(recorded.get("module_imports", []))
            mod = next((m for m in mods if m != "Lean"), "Init")
            fresh = self.decompile_module_theorems(mod, [decl], level="statement")[0]
        return compare_manifests(recorded, fresh.sync_manifest)
