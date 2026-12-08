"""Curry–Howard Scoped Proof-Term Decompiler (`Lean.Expr` value -> Scoped Derivation Tree).

Mirrors the machine-checked natural-deduction decompiler in `src/lean/MorphProofDecompilation.lean`:
- Reconstructs scoped natural-deduction derivations from actual elaborated `Lean.Expr` proof terms.
- Preserves binder identity, hypothesis scope, witness dependencies, branch-local assumptions,
  induction hypotheses, classical reasoning markers, and referenced mathematical theorems.
- Never flattens branch-local scopes (`CaseSplit`, `DisjunctionElim`, `Induction`) into an unscoped DAG.
- Delegates tactic-generated kernel certificates cleanly to `certificate_decoder.py`, always
  labeling each step with its honest `ReconstructionKind`.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any

from ..ast_nodes import (
    BinOp,
    Expr,
    IntLit,
    PropExpr,
    Var,
    format_expr,
    format_prop,
)
from ..semantics.substitution import (
    SubstitutionUnsupported,
    free_vars_prop,
    subst_prop,
)
from .certificate_decoder import (
    ReconstructedCertStep,
    detect_tactic_families,
    extract_mathematical_lemmas,
    reconstruct_statement_certificate,
    reconstruct_tactic_certificate,
)
from .normal_form import DifferenceCertificate, PolynomialNormalForm
from .expression_decoder import DecodedStatement, LeanExprDecoder, _head_const
from .lean_environment import ExtractedDeclaration
from .status import ReconstructionKind


# Lean term-construction wrappers used by tactics to package kernel certificates.
# A structural trace whose ONLY non-intro step is one of these is not an exact
# mathematical reconstruction when kernel `proof_deps` evidence a certificate family
# (e.g. `nlinarith` -> `le_of_not_gt`, `field_simp` -> `of_eq_true`).
_WRAPPER_PLUMBING_HEADS = frozenset({
    "le_of_not_gt",
    "of_eq_true",
    "id",
    "congrArg",
})

# Lean decidability plumbing used by `omega`/`decide`-style closers to wrap a
# decision procedure into a propositional argument. A trace whose ONLY non-intro
# steps cite these carries no mathematical content beyond the underlying
# decision procedure; the statement-driven certificate reconstruction runs
# regardless of kernel family evidence (Round 8 M1, OB-R6-01).
_DECIDABILITY_PLUMBING_HEADS = frozenset({
    "Decidable.byContradiction",
    "Decidable.byCases",
    "Decidable.decide",
    "of_decide_eq_true",
})

# Tactic-certificate families that `reconstruct_tactic_certificate` turns into
# explicit mathematical reconstruction steps.
_CERTIFICATE_FAMILIES = frozenset({
    "sos_positivity_certificate",
    "ring_certificate",
    "norm_num_certificate",
    "computational_decide",
    "linear_omega_certificate",
    "field_cancellation_certificate",
    "grind_smt_certificate",
})


@dataclass(frozen=True)
class InductionCertificate:
    """Genuine `Nat.rec` structural-induction data decoded from a proof term.

    `base_prop`, `ih_prop`, and `step_prop` are faithful beta-instances of the
    extracted motive (`motive 0`, `motive k`, `motive (k + 1)`), computed by
    capture-avoiding named substitution into the motive body -- never prose
    scraped from a branch label. `induction_var` is resolved from the recursor
    target through the ambient binder context. `motive_is_goal` records the
    conservative syntactic gate: whether the motive instance at the induction
    variable is identical to the decoded theorem conclusion. Only a certificate
    passing that gate may be emitted as goal-family induction discourse; the
    Lean kernel re-verifies the emitted `induction` proof regardless.
    """

    induction_var: str
    base_prop: PropExpr
    ih_prop: PropExpr
    step_prop: PropExpr
    ind_name: str = "k"
    ih_name: str = "ih"
    motive_is_goal: bool = False
    motive_head: str = "Nat.rec"

    def to_dict(self) -> dict[str, Any]:
        return {
            "induction_var": self.induction_var,
            "base_prop": self.base_prop.to_dict(),
            "ih_prop": self.ih_prop.to_dict(),
            "step_prop": self.step_prop.to_dict(),
            "ind_name": self.ind_name,
            "ih_name": self.ih_name,
            "motive_is_goal": self.motive_is_goal,
            "motive_head": self.motive_head,
        }


@dataclass
class DerivStep:
    """One scoped step in a reconstructed natural-deduction proof derivation."""

    step_id: str
    rule: str  # "intro_var" | "intro_hyp" | "let_def" | "have" | "and_intro" | "and_elim" | "or_intro" | "or_elim" | "exists_intro" | "exists_elim" | "contradiction" | "classical_cases" | "induction" | "eq_refl" | "eq_chain" | "apply_theorem" | "use_hyp" | "certificate"
    kind: ReconstructionKind
    scope_id: int
    statement: str
    justification: str
    deps: list[str] = field(default_factory=list)
    cited_theorems: list[str] = field(default_factory=list)
    witness: str | None = None
    is_classical: bool = False
    is_computational: bool = False
    branches: list[list[DerivStep]] = field(default_factory=list)  # preserved child scopes!
    branch_labels: list[str] = field(default_factory=list)
    # Machine-readable justification data propagated from reconstructed certificate steps
    # (Round 6: explicit `By theorem sq_nonneg(<sos_base>)` / `Since <field_deps>` discourse)
    sos_base: str | None = None
    field_deps: list[str] = field(default_factory=list)
    # Machine-readable certificate data (Round 8 M1): preserved verbatim through
    # compression so the discourse generator can re-check chain consistency.
    normal_form_data: PolynomialNormalForm | None = None
    difference_data: DifferenceCertificate | None = None
    # Round 8 M2 (OB-R6-02): the decoded condition proposition of a classical
    # case split, carried as a machine-checked `PropExpr` (never prose scraped from
    # a branch label) so the discourse generator can re-emit the `Consider two
    # cases:` structure with an independently re-parseable condition.
    case_condition: PropExpr | None = None
    # Round 8 M2 (OB-R6-02): genuine `Nat.rec` induction data (motive instances
    # computed by capture-avoiding substitution). Propagated through compression
    # so the discourse generator can re-emit the `By induction on` structure with
    # machine-checked base/step propositions.
    induction_data: InductionCertificate | None = None

    def to_dict(self) -> dict[str, Any]:
        d: dict[str, Any] = {
            "step_id": self.step_id,
            "rule": self.rule,
            "kind": self.kind.value,
            "scope_id": self.scope_id,
            "statement": self.statement,
            "justification": self.justification,
            "deps": list(self.deps),
            "cited_theorems": list(self.cited_theorems),
            "is_classical": self.is_classical,
            "is_computational": self.is_computational,
        }
        if self.witness is not None:
            d["witness"] = self.witness
        if self.sos_base is not None:
            d["sos_base"] = self.sos_base
        if self.field_deps:
            d["field_deps"] = list(self.field_deps)
        if self.normal_form_data is not None:
            d["normal_form_data"] = self.normal_form_data.to_dict()
        if self.difference_data is not None:
            d["difference_data"] = self.difference_data.to_dict()
        if self.case_condition is not None:
            d["case_condition"] = self.case_condition.to_dict()
        if self.induction_data is not None:
            d["induction_data"] = self.induction_data.to_dict()
        if self.branches:
            d["branches"] = [
                {"label": lbl, "steps": [s.to_dict() for s in br]}
                for lbl, br in zip(self.branch_labels, self.branches)
            ]
        return d


@dataclass
class ScopedDerivation:
    """Complete scoped natural-deduction derivation reconstructed from a verified Lean proof."""

    theorem_name: str
    steps: list[DerivStep] = field(default_factory=list)
    primary_kind: ReconstructionKind = ReconstructionKind.UNSUPPORTED
    uses_classical: bool = False
    uses_computational: bool = False
    cited_theorems: list[str] = field(default_factory=list)
    opaque_steps: list[str] = field(default_factory=list)

    def all_steps_flat(self) -> list[DerivStep]:
        out: list[DerivStep] = []

        def walk(ss: list[DerivStep]) -> None:
            for s in ss:
                out.append(s)
                for br in s.branches:
                    walk(br)

        walk(self.steps)
        return out

    def to_dict(self) -> dict[str, Any]:
        return {
            "theorem_name": self.theorem_name,
            "primary_kind": self.primary_kind.value,
            "uses_classical": self.uses_classical,
            "uses_computational": self.uses_computational,
            "cited_theorems": list(self.cited_theorems),
            "opaque_steps": list(self.opaque_steps),
            "steps": [s.to_dict() for s in self.steps],
        }


class ProofTermDecompiler:
    """Walks an elaborated `Lean.Expr` proof term to build a scoped natural-deduction tree."""

    def __init__(self, extracted: ExtractedDeclaration, decoded: DecodedStatement) -> None:
        self.extracted = extracted
        self.decoded = decoded
        self.expr_dec = LeanExprDecoder()
        for b in decoded.binders:
            self.expr_dec.var_types[b.name] = b.ty
        self._step_counter = 0
        self._scope_counter = 0
        self.uses_classical = extracted.is_classical
        self.uses_computational = False
        self.cited: list[str] = []
        self.opaque: list[str] = []

    def _fresh_step(self, prefix: str = "s") -> str:
        self._step_counter += 1
        return f"{prefix}{self._step_counter}"

    def _fresh_scope(self) -> int:
        self._scope_counter += 1
        return self._scope_counter

    def _add_cited(self, name: str) -> None:
        if name and name not in self.cited:
            self.cited.append(name)

    def decompile(self) -> ScopedDerivation:
        if not self.extracted.has_value or self.extracted.value_expr is None:
            cert_steps = reconstruct_tactic_certificate(self.extracted, self.decoded)
            steps = [
                DerivStep(
                    step_id=cs.step_id,
                    rule="apply_theorem",
                    kind=cs.kind,
                    scope_id=0,
                    statement=cs.claim,
                    justification=cs.justification,
                    cited_theorems=cs.cited_theorems,
                )
                for cs in cert_steps
            ]
            return ScopedDerivation(
                theorem_name=self.extracted.name,
                steps=steps,
                primary_kind=ReconstructionKind.VERIFIED_THEOREM_REFERENCE,
                uses_classical=self.uses_classical,
                cited_theorems=[self.extracted.name],
            )

        steps: list[DerivStep] = []
        ctx: list[str] = []

        # Map outer lambda binders directly to the decoded binders/assumptions
        node = self.extracted.value_expr
        param_names: list[str] = (
            [tp for tp, _ in self.decoded.type_params]
            + [f"_inst_{i+1}" for i in range(len(self.decoded.typeclass_constraints))]
            + [b.name for b in self.decoded.binders]
            + [a.name for a in self.decoded.assumptions]
        )
        binder_map = {b.name: b.ty.render_ir() for b in self.decoded.binders}
        hyp_map = {a.name: format_prop(a.prop) for a in self.decoded.assumptions}

        p_idx = 0
        while isinstance(node, dict) and node.get("k") == "lam":
            bi = str(node.get("bi", "default"))
            raw_n = str(node.get("n", "x"))
            pname = param_names[p_idx] if p_idx < len(param_names) else raw_n
            p_idx += 1
            ctx.insert(0, pname)
            if pname in binder_map:
                steps.append(
                    DerivStep(
                        step_id=self._fresh_step("intro"),
                        rule="intro_var",
                        kind=ReconstructionKind.EXACT_TRACE_RECONSTRUCTION,
                        scope_id=0,
                        statement=f"Fix {pname} : {binder_map[pname]}",
                        justification="Universal introduction (binder from theorem statement).",
                    )
                )
            elif pname in hyp_map:
                steps.append(
                    DerivStep(
                        step_id=self._fresh_step("asm"),
                        rule="intro_hyp",
                        kind=ReconstructionKind.EXACT_TRACE_RECONSTRUCTION,
                        scope_id=0,
                        statement=f"Assume {pname} : {hyp_map[pname]}",
                        justification="Hypothesis introduction.",
                    )
                )
            node = node.get("body")

        # Decompile the inner proof body
        body_steps, exact_hit = self._decode_proof_node(node, ctx, scope_id=0, depth=0)
        steps.extend(body_steps)

        # Round 6 (OB-R5-02/OB-R5-04 honesty fix): a structural trace consisting SOLELY of
        # an opaque tactic-certificate wrapper application (e.g. `le_of_not_gt` around an
        # `nlinarith` certificate, or `of_eq_true` around a `field_simp` normalisation) is
        # NOT an exact mathematical reconstruction. When kernel `proof_deps` evidence shows
        # a tactic-certificate family, replace the wrapper with the honest family
        # reconstruction instead of emitting an unjustified derivation.
        fams = detect_tactic_families(self.extracted.proof_deps, self.extracted.source_snippet)
        non_intro = [s for s in steps if s.rule not in ("intro_var", "intro_hyp")]
        wrapper_only = bool(non_intro) and all(
            s.rule == "apply_theorem"
            and len(s.cited_theorems) == 1
            and s.cited_theorems[0] in _WRAPPER_PLUMBING_HEADS
            for s in non_intro
        )
        family_evidenced = any(f in _CERTIFICATE_FAMILIES for f in fams)
        if not exact_hit or (wrapper_only and family_evidenced):
            cert_steps = reconstruct_tactic_certificate(self.extracted, self.decoded)
            if wrapper_only and cert_steps and all(
                cs.kind
                in (
                    ReconstructionKind.CERTIFIED_ALTERNATIVE_DERIVATION,
                    ReconstructionKind.COMPUTATIONAL_CERTIFICATE,
                    ReconstructionKind.VERIFIED_THEOREM_REFERENCE,
                )
                for cs in cert_steps
            ):
                # The wrapper lemma carries no mathematical content; the family
                # reconstruction supersedes it (cited lemmas are preserved below).
                steps = [
                    s
                    for s in steps
                    if not (
                        s.rule == "apply_theorem"
                        and len(s.cited_theorems) == 1
                        and s.cited_theorems[0] in _WRAPPER_PLUMBING_HEADS
                    )
                ]
            for cs in cert_steps:
                if cs.is_computational:
                    self.uses_computational = True
                if cs.is_classical:
                    self.uses_classical = True
                for t in cs.cited_theorems:
                    self._add_cited(t)
                steps.append(
                    DerivStep(
                        step_id=cs.step_id,
                        rule="certificate",
                        kind=cs.kind,
                        scope_id=0,
                        statement=cs.claim,
                        justification=cs.justification,
                        cited_theorems=cs.cited_theorems,
                        is_classical=cs.is_classical,
                        is_computational=cs.is_computational,
                        sos_base=cs.sos_base,
                        field_deps=list(cs.field_deps),
                        normal_form_data=cs.normal_form_data,
                        difference_data=cs.difference_data,
                    )
                )

        # Round 8 M1 (OB-R6-01): a structural trace whose ONLY non-intro steps cite
        # pure decidability plumbing (e.g. `Decidable.byContradiction` around an
        # `omega` goal) carries no mathematical content. The statement-driven
        # certificate reconstruction runs regardless of family evidence; if it
        # produces nothing (`None`), the original steps are left untouched.
        def _is_tactic_plumbing_citation(cited: str) -> bool:
            if cited in _DECIDABILITY_PLUMBING_HEADS:
                return True
            # Anonymous tactic-synthesized auxiliary declarations (e.g.
            # `X._proof_1_1`, created by `omega` when closing a `≠` goal) carry no
            # user-facing mathematical content: they are internal packaging of a
            # decision procedure, exactly like the named plumbing heads above.
            return cited.startswith(f"{self.extracted.name}._proof_")

        non_intro = [s for s in steps if s.rule not in ("intro_var", "intro_hyp")]
        decidability_only = bool(non_intro) and all(
            s.rule == "apply_theorem"
            and len(s.cited_theorems) == 1
            and _is_tactic_plumbing_citation(s.cited_theorems[0])
            for s in non_intro
        )
        if decidability_only:
            stmt_steps = reconstruct_statement_certificate(self.decoded)
            if stmt_steps is not None:
                steps = [
                    s
                    for s in steps
                    if s.rule in ("intro_var", "intro_hyp")
                ]
                for cs in stmt_steps:
                    if cs.is_computational:
                        self.uses_computational = True
                    if cs.is_classical:
                        self.uses_classical = True
                    for t in cs.cited_theorems:
                        self._add_cited(t)
                    steps.append(
                        DerivStep(
                            step_id=cs.step_id,
                            rule="certificate",
                            kind=cs.kind,
                            scope_id=0,
                            statement=cs.claim,
                            justification=cs.justification,
                            cited_theorems=cs.cited_theorems,
                            is_classical=cs.is_classical,
                            is_computational=cs.is_computational,
                            sos_base=cs.sos_base,
                            field_deps=list(cs.field_deps),
                            normal_form_data=cs.normal_form_data,
                            difference_data=cs.difference_data,
                        )
                    )

        # Determine honest overall primary_kind
        non_intro = [s for s in steps if s.rule not in ("intro_var", "intro_hyp")]
        if non_intro and all(s.kind == ReconstructionKind.EXACT_TRACE_RECONSTRUCTION for s in non_intro):
            primary = ReconstructionKind.EXACT_TRACE_RECONSTRUCTION
        elif any(s.kind == ReconstructionKind.COMPUTATIONAL_CERTIFICATE for s in non_intro):
            primary = ReconstructionKind.COMPUTATIONAL_CERTIFICATE
        elif any(s.kind == ReconstructionKind.CERTIFIED_ALTERNATIVE_DERIVATION for s in non_intro):
            primary = ReconstructionKind.CERTIFIED_ALTERNATIVE_DERIVATION
        elif any(s.kind == ReconstructionKind.VERIFIED_THEOREM_REFERENCE for s in non_intro):
            primary = ReconstructionKind.VERIFIED_THEOREM_REFERENCE
        else:
            primary = ReconstructionKind.PARTIAL_EXPLANATION

        for ml in extract_mathematical_lemmas(self.extracted.proof_deps):
            self._add_cited(ml)

        return ScopedDerivation(
            theorem_name=self.extracted.name,
            steps=steps,
            primary_kind=primary,
            uses_classical=self.uses_classical,
            uses_computational=self.uses_computational,
            cited_theorems=list(self.cited),
            opaque_steps=list(self.opaque),
        )

    def _resolve_induction_var(self, target_node: Any, ctx: list[str]) -> str | None:
        """Resolve the induction variable from a recursor target (bvar -> context name)."""
        if isinstance(target_node, dict) and target_node.get("k") == "bvar":
            idx = int(target_node.get("i", 0))
            if 0 <= idx < len(ctx):
                return ctx[idx]
        return None

    def _decode_induction_certificate(
        self, head: str, args: list[Any], ctx: list[str]
    ) -> tuple[InductionCertificate, dict[str, Any], dict[str, Any]] | None:
        """Identify motive/base/step/target of a Nat recursor and compute the genuine
        base/step propositions by capture-avoiding motive instantiation.

        Returns `None` (honest disclosure) when the shape is not recognizable, the
        target is not a resolvable local, the motive body does not decode to a
        proposition, or a sound substitution instance is not expressible.
        """
        if len(args) != 4:
            return None
        if head in ("Nat.rec", "Nat.casesOn"):
            motive_node, base_node, step_node, target_node = args
        else:  # Nat.recOn / Nat.brecOn apply the target first
            target_node, motive_node, base_node, step_node = args
        if not (isinstance(motive_node, dict) and motive_node.get("k") == "lam"):
            return None
        motive_body = motive_node.get("body")
        if not isinstance(motive_body, dict):
            return None
        ind_var = self._resolve_induction_var(target_node, ctx)
        if ind_var is None:
            return None
        m_name = "m_motive"
        while m_name in ctx:
            m_name += "_"
        try:
            motive_prop = self.expr_dec.decode_prop(motive_body, [m_name] + ctx)
            # A motive body the semantic decoder cannot recognize carries no
            # recoverable proposition; refuse rather than emit opaque instances.
            if getattr(motive_prop, "pred", "").startswith("opaque:"):
                return None
            taken = set(ctx) | free_vars_prop(motive_prop)
            ind_name = "k"
            while ind_name in taken:
                ind_name += "_"
            ih_name = "ih"
            while ih_name in taken:
                ih_name += "_"
            repl_k = Var(ind_name)
            base_prop = subst_prop(motive_prop, m_name, IntLit(0))
            ih_prop = subst_prop(motive_prop, m_name, repl_k)
            step_prop = subst_prop(motive_prop, m_name, BinOp("add", repl_k, IntLit(1)))
            motive_at_var = subst_prop(motive_prop, m_name, Var(ind_var))
        except SubstitutionUnsupported:
            return None
        # Conservative honesty gate: claim goal-family induction discourse only when
        # the motive instance at the induction variable is syntactically the decoded
        # conclusion. Definitionally-equal-but-syntactically-different motives fall
        # through to the honest note path (the kernel remains the final arbiter).
        motive_is_goal = (
            self.decoded.conclusion is not None
            and motive_at_var.to_dict() == self.decoded.conclusion.to_dict()
        )
        cert = InductionCertificate(
            induction_var=ind_var,
            base_prop=base_prop,
            ih_prop=ih_prop,
            step_prop=step_prop,
            ind_name=ind_name,
            ih_name=ih_name,
            motive_is_goal=motive_is_goal,
            motive_head=head,
        )
        return cert, base_node, step_node

    def _decode_proof_node(
        self,
        node: dict[str, Any] | None,
        ctx: list[str],
        scope_id: int,
        depth: int,
    ) -> tuple[list[DerivStep], bool]:
        """Return `(steps, exact_structural_reconstruction)`."""
        if not isinstance(node, dict) or depth > 12:
            return [], False
        k = node.get("k")

        # Direct hypothesis use (`bvar`)
        if k == "bvar":
            idx = int(node.get("i", 0))
            hname = ctx[idx] if 0 <= idx < len(ctx) else f"h_{idx}"
            return [
                DerivStep(
                    step_id=self._fresh_step("hyp"),
                    rule="use_hyp",
                    kind=ReconstructionKind.EXACT_TRACE_RECONSTRUCTION,
                    scope_id=scope_id,
                    statement=f"Conclude directly from hypothesis `{hname}`",
                    justification=f"Direct hypothesis reference (`{hname}`).",
                    deps=[hname],
                )
            ], True

        # Local `let` / `have` step (`letE`)
        if k == "let":
            lname = str(node.get("n", "h_step"))
            if "✝" in lname or not lname:
                lname = f"h_step_{self._step_counter + 1}"
            ty_prop = self.expr_dec.decode_prop(node.get("ty"), ctx)
            prop_s = format_prop(ty_prop)
            val_steps, val_ok = self._decode_proof_node(node.get("val"), ctx, scope_id, depth + 1)
            step_here = DerivStep(
                step_id=self._fresh_step("have"),
                rule="have",
                kind=ReconstructionKind.EXACT_TRACE_RECONSTRUCTION if val_ok else ReconstructionKind.PARTIAL_EXPLANATION,
                scope_id=scope_id,
                statement=f"{lname} : {prop_s}",
                justification=(val_steps[-1].justification if val_steps else "Intermediate verified deduction."),
                cited_theorems=val_steps[-1].cited_theorems if val_steps else [],
            )
            rest_steps, rest_ok = self._decode_proof_node(node.get("body"), [lname] + ctx, scope_id, depth + 1)
            return [step_here] + rest_steps, (val_ok and rest_ok)

        # Projection (`And.left` / `And.right`)
        if k == "proj":
            sname = str(node.get("s", ""))
            pidx = int(node.get("i", 0))
            if sname == "And":
                inner_e = node.get("e")
                dep_name = ""
                if isinstance(inner_e, dict) and inner_e.get("k") == "bvar":
                    bi = int(inner_e.get("i", 0))
                    dep_name = ctx[bi] if 0 <= bi < len(ctx) else ""
                side = "first" if pidx == 0 else "second"
                return [
                    DerivStep(
                        step_id=self._fresh_step("and_elim"),
                        rule="and_elim",
                        kind=ReconstructionKind.EXACT_TRACE_RECONSTRUCTION,
                        scope_id=scope_id,
                        statement=f"Extract {side} conjunct" + (f" from `{dep_name}`" if dep_name else ""),
                        justification=f"Conjunction elimination (`And.{'left' if pidx == 0 else 'right'}`).",
                        deps=[dep_name] if dep_name else [],
                    )
                ], True

        if k == "const":
            cn = str(node.get("n", ""))
            if cn == "True.intro":
                return [
                    DerivStep(
                        step_id=self._fresh_step("triv"),
                        rule="eq_refl",
                        kind=ReconstructionKind.EXACT_TRACE_RECONSTRUCTION,
                        scope_id=scope_id,
                        statement="True holds trivially",
                        justification="Truth introduction (`True.intro`).",
                    )
                ], True
            self._add_cited(cn)
            return [
                DerivStep(
                    step_id=self._fresh_step("thm"),
                    rule="apply_theorem",
                    kind=ReconstructionKind.EXACT_TRACE_RECONSTRUCTION,
                    scope_id=scope_id,
                    statement=f"Apply verified theorem `{cn}`",
                    justification=f"Direct reference to `{cn}`.",
                    cited_theorems=[cn],
                )
            ], True

        if k == "app":
            head = _head_const(node) or ""
            args = node.get("args", [])

            # `Eq.refl` / definitional equality (hand-written `rfl` terms extract as `rfl`)
            if head in ("Eq.refl", "rfl"):
                val_s = format_expr(self.expr_dec.decode_expr(args[-1], ctx)) if args else ""
                return [
                    DerivStep(
                        step_id=self._fresh_step("refl"),
                        rule="eq_refl",
                        kind=ReconstructionKind.EXACT_TRACE_RECONSTRUCTION,
                        scope_id=scope_id,
                        statement=f"Both sides are definitionally equal ({val_s} = {val_s})" if val_s else "Holds by reflexivity",
                        justification="Definitional equality (`Eq.refl`).",
                    )
                ], True

            # `And.intro`
            if head == "And.intro" and len(args) >= 2:
                s1, ok1 = self._decode_proof_node(args[-2], ctx, scope_id, depth + 1)
                s2, ok2 = self._decode_proof_node(args[-1], ctx, scope_id, depth + 1)
                return [
                    DerivStep(
                        step_id=self._fresh_step("and_intro"),
                        rule="and_intro",
                        kind=ReconstructionKind.EXACT_TRACE_RECONSTRUCTION if (ok1 and ok2) else ReconstructionKind.PARTIAL_EXPLANATION,
                        scope_id=scope_id,
                        statement="Establish both conjuncts independently",
                        justification="Conjunction introduction (`And.intro`).",
                        branches=[s1, s2],
                        branch_labels=["Left conjunct", "Right conjunct"],
                    )
                ], (ok1 and ok2)

            if head in ("And.left", "And.right") and args:
                s1, ok1 = self._decode_proof_node(args[-1], ctx, scope_id, depth + 1)
                side = "left" if head == "And.left" else "right"
                return s1 + [
                    DerivStep(
                        step_id=self._fresh_step("and_elim"),
                        rule="and_elim",
                        kind=ReconstructionKind.EXACT_TRACE_RECONSTRUCTION if ok1 else ReconstructionKind.PARTIAL_EXPLANATION,
                        scope_id=scope_id,
                        statement=f"Project the {side} conjunct",
                        justification=f"Conjunction elimination (`{head}`).",
                    )
                ], ok1

            # `Or.inl` / `Or.inr`
            if head in ("Or.inl", "Or.inr") and args:
                s1, ok1 = self._decode_proof_node(args[-1], ctx, scope_id, depth + 1)
                side = "left" if head == "Or.inl" else "right"
                return s1 + [
                    DerivStep(
                        step_id=self._fresh_step("or_intro"),
                        rule="or_intro",
                        kind=ReconstructionKind.EXACT_TRACE_RECONSTRUCTION if ok1 else ReconstructionKind.PARTIAL_EXPLANATION,
                        scope_id=scope_id,
                        statement=f"Conclude disjunction via its {side} disjunct",
                        justification=f"Disjunction introduction (`{head}`).",
                    )
                ], ok1

            # `Or.elim` / `Or.casesOn` (preserves isolated branch scopes!)
            if head in ("Or.elim", "Or.casesOn") and len(args) >= 3:
                sc1, sc2 = self._fresh_scope(), self._fresh_scope()
                b1_node = args[-2]
                b2_node = args[-1]
                b1_ctx = [str(b1_node.get("n", "h_left"))] + ctx if isinstance(b1_node, dict) and b1_node.get("k") == "lam" else ctx
                b2_ctx = [str(b2_node.get("n", "h_right"))] + ctx if isinstance(b2_node, dict) and b2_node.get("k") == "lam" else ctx
                b1_body = b1_node.get("body") if isinstance(b1_node, dict) and b1_node.get("k") == "lam" else b1_node
                b2_body = b2_node.get("body") if isinstance(b2_node, dict) and b2_node.get("k") == "lam" else b2_node
                s1, ok1 = self._decode_proof_node(b1_body, b1_ctx, sc1, depth + 1)
                s2, ok2 = self._decode_proof_node(b2_body, b2_ctx, sc2, depth + 1)
                return [
                    DerivStep(
                        step_id=self._fresh_step("or_elim"),
                        rule="or_elim",
                        kind=ReconstructionKind.EXACT_TRACE_RECONSTRUCTION if (ok1 and ok2) else ReconstructionKind.PARTIAL_EXPLANATION,
                        scope_id=scope_id,
                        statement="Case analysis on disjunction",
                        justification=f"Disjunction elimination (`{head}`) with discharged branch hypotheses.",
                        branches=[s1, s2],
                        branch_labels=["Case 1 (left disjunct)", "Case 2 (right disjunct)"],
                    )
                ], (ok1 and ok2)

            # `Exists.intro` (extracts exact mathematical witness!)
            if head == "Exists.intro" and len(args) >= 4:
                witness_expr = self.expr_dec.decode_expr(args[-2], ctx)
                witness_s = format_expr(witness_expr)
                body_steps, ok_b = self._decode_proof_node(args[-1], ctx, scope_id, depth + 1)
                return [
                    DerivStep(
                        step_id=self._fresh_step("exists_intro"),
                        rule="exists_intro",
                        kind=ReconstructionKind.EXACT_TRACE_RECONSTRUCTION if ok_b else ReconstructionKind.CERTIFIED_ALTERNATIVE_DERIVATION,
                        scope_id=scope_id,
                        statement=f"Exhibit explicit witness `{witness_s}`",
                        justification=f"Existential introduction (`Exists.intro`) with witness `{witness_s}`.",
                        witness=witness_s,
                    )
                ] + body_steps, True

            # `Classical.byCases` / `dite` / `Decidable.byCases`
            if head in ("Classical.byCases", "Decidable.byCases", "dite") and len(args) >= 3:
                is_cl = head == "Classical.byCases"
                if is_cl:
                    self.uses_classical = True
                cond_prop = self.expr_dec.decode_prop(args[0], ctx)
                cond_s = format_prop(cond_prop)
                sc1, sc2 = self._fresh_scope(), self._fresh_scope()
                p1, p2 = args[-2], args[-1]
                b1_body = p1.get("body") if isinstance(p1, dict) and p1.get("k") == "lam" else p1
                b2_body = p2.get("body") if isinstance(p2, dict) and p2.get("k") == "lam" else p2
                s1, ok1 = self._decode_proof_node(b1_body, ["h_pos"] + ctx, sc1, depth + 1)
                s2, ok2 = self._decode_proof_node(b2_body, ["h_neg"] + ctx, sc2, depth + 1)
                return [
                    DerivStep(
                        step_id=self._fresh_step("cases"),
                        rule="classical_cases",
                        kind=ReconstructionKind.EXACT_TRACE_RECONSTRUCTION if (ok1 and ok2) else ReconstructionKind.PARTIAL_EXPLANATION,
                        scope_id=scope_id,
                        statement=f"Split into two complementary cases on `{cond_s}`",
                        justification=(
                            "Classical law of excluded middle (`Classical.byCases`); branch hypotheses are discharged."
                            if is_cl
                            else f"Decidable case split (`{head}`); branch hypotheses are discharged."
                        ),
                        is_classical=is_cl,
                        branches=[s1, s2],
                        branch_labels=[f"Case 1: {cond_s}", f"Case 2: ¬({cond_s})"],
                        case_condition=cond_prop,
                    )
                ], (ok1 and ok2)

            # `Nat.rec` / `Nat.recOn` / `Nat.brecOn` / `Nat.casesOn` (structural induction)
            # Round 8 M2 (OB-R6-02): genuine motive-instance decoding. The extracted
            # motive is beta-instantiated at `0`, `k`, and `k + 1` via capture-avoiding
            # substitution, and the induction variable is resolved from the recursor
            # target. When the motive/base/step cannot be identified by shape, the
            # result is an honest PARTIAL_EXPLANATION disclosure -- never fabricated
            # branches claimed as exact.
            if head in ("Nat.rec", "Nat.recOn", "Nat.brecOn", "Nat.casesOn"):
                decoded_ind = self._decode_induction_certificate(head, args, ctx)
                if decoded_ind is None:
                    return [
                        DerivStep(
                            step_id=self._fresh_step("ind"),
                            rule="induction",
                            kind=ReconstructionKind.PARTIAL_EXPLANATION,
                            scope_id=scope_id,
                            statement=(
                                "Structural induction recognized; motive/base/step not recoverable at this depth"
                            ),
                            justification=(
                                f"Natural-number induction (`{head}`) recognized, but its motive, base, and step "
                                "arguments could not be identified; no branch propositions are claimed."
                            ),
                            cited_theorems=[head],
                        )
                    ], False
                cert, base_node, step_node = decoded_ind
                sc_base, sc_step = self._fresh_scope(), self._fresh_scope()
                base_steps, ok_base = self._decode_proof_node(base_node, ctx, sc_base, depth + 1)
                # Step argument is `fun k ih => body`: peel both binders and decode the
                # body with [ih_name, ind_name] prepended (term bvar 0 = ih, bvar 1 = k).
                sn = step_node
                peeled = 0
                while peeled < 2 and isinstance(sn, dict) and sn.get("k") == "lam":
                    sn = sn.get("body")
                    peeled += 1
                if sn is None:
                    sn = step_node
                step_ctx = [cert.ih_name, cert.ind_name] + ctx
                step_steps, ok_step = self._decode_proof_node(sn, step_ctx, sc_step, depth + 1)
                return [
                    DerivStep(
                        step_id=self._fresh_step("ind"),
                        rule="induction",
                        kind=(
                            ReconstructionKind.EXACT_TRACE_RECONSTRUCTION
                            if (ok_base and ok_step)
                            else ReconstructionKind.PARTIAL_EXPLANATION
                        ),
                        scope_id=scope_id,
                        statement=f"Proof by structural induction on `{cert.induction_var}`",
                        justification=(
                            f"Natural-number induction (`{cert.motive_head}`): the base and inductive-step "
                            "propositions are faithful motive instances, re-derived as kernel-checkable obligations."
                        ),
                        cited_theorems=[cert.motive_head],
                        branches=[base_steps, step_steps],
                        branch_labels=["Base case (0)", f"Inductive step ({cert.ind_name} + 1)"],
                        induction_data=cert,
                    )
                ], (ok_base and ok_step)

            # `False.elim` / `absurd`
            if head in ("False.elim", "absurd"):
                return [
                    DerivStep(
                        step_id=self._fresh_step("contra"),
                        rule="contradiction",
                        kind=ReconstructionKind.EXACT_TRACE_RECONSTRUCTION,
                        scope_id=scope_id,
                        statement="Derive the goal by contradiction",
                        justification=f"Ex falso quodlibet (`{head}`).",
                    )
                ], True

            # `of_decide_eq_true` -> Computational certificate
            if head == "of_decide_eq_true":
                self.uses_computational = True
                return [], False  # Hand off to certificate_decoder for clean COMPUTATIONAL_CERTIFICATE

            # `Eq.trans` / `Eq.symm` / `Eq.mp` / `Eq.mpr`
            if head in ("Eq.trans", "Eq.symm", "Eq.mp", "Eq.mpr", "Eq.subst"):
                self._add_cited(head)
                return [
                    DerivStep(
                        step_id=self._fresh_step("eq"),
                        rule="eq_chain",
                        kind=ReconstructionKind.EXACT_TRACE_RECONSTRUCTION,
                        scope_id=scope_id,
                        statement=f"Equational reasoning step (`{head}`)",
                        justification=f"Equality rewriting / transitivity via `{head}`.",
                        cited_theorems=[head],
                    )
                ], True

            # Application of a local hypothesis (`fn` is `bvar`) -> Modus Ponens!
            fn_node = node.get("fn")
            if isinstance(fn_node, dict) and fn_node.get("k") == "bvar":
                fi = int(fn_node.get("i", 0))
                hfn = ctx[fi] if 0 <= fi < len(ctx) else f"h_{fi}"
                arg_deps: list[str] = [hfn]
                for a in args:
                    if isinstance(a, dict) and a.get("k") == "bvar":
                        ai = int(a.get("i", 0))
                        if 0 <= ai < len(ctx):
                            arg_deps.append(ctx[ai])
                return [
                    DerivStep(
                        step_id=self._fresh_step("mp"),
                        rule="use_hyp",
                        kind=ReconstructionKind.EXACT_TRACE_RECONSTRUCTION,
                        scope_id=scope_id,
                        statement=f"Apply hypothesis `{hfn}`" + (f" to {', '.join(arg_deps[1:])}" if len(arg_deps) > 1 else ""),
                        justification="Implication elimination (modus ponens).",
                        deps=arg_deps,
                    )
                ], True

            # Direct verified theorem application (non-tactic mathematical lemma)
            if head and not any(head.startswith(p) for p in ("Mathlib.Tactic.", "Mathlib.Meta.", "Int.Linear.", "Omega.", "Lean.Grind", "Grind.")):
                self._add_cited(head)
                return [
                    DerivStep(
                        step_id=self._fresh_step("thm"),
                        rule="apply_theorem",
                        kind=ReconstructionKind.VERIFIED_THEOREM_REFERENCE,
                        scope_id=scope_id,
                        statement=f"Apply verified theorem `{head}`",
                        justification=f"Direct instantiation of `{head}`.",
                        cited_theorems=[head],
                    )
                ], True

        return [], False


def decompile_proof_term(extracted: ExtractedDeclaration, decoded: DecodedStatement) -> ScopedDerivation:
    """Top-level entry point: decompile an extracted Lean declaration's proof term into `ScopedDerivation`."""
    return ProofTermDecompiler(extracted, decoded).decompile()
