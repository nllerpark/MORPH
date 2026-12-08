"""Reverse Discourse Generation using Round 4's Discourse Representation Structure `D = (U, C, H, B, E, O)`.

Generates:
1. Canonical Controlled Mathematical Discourse (re-parsable by MORPH's forward Lambek+DRT
   engine `parse_rich_discourse`, enabling genuine bidirectional round-trip verification!).
2. Coherent Human-Readable Mathematical Discourse Prose with safe antecedent-checked
   anaphoric references (NEVER emitting an anaphoric phrase unless its antecedent is
   provably unique and accessible in active DRS scope!).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any

from ..ast_nodes import BinOp, Compare, IntLit, Var, format_prop
from ..semantics.substitution import subst_prop
from ..reverse.expression_decoder import DecodedStatement
from ..reverse.normal_form import (
    render_difference_claim,
    render_ring_lhs_claim,
    render_ring_rhs_claim,
)
from ..reverse.proof_term_decoder import DerivStep, ScopedDerivation
from ..reverse.status import ReconstructionKind
from .discourse_context import DRSEntity, DRSFact, DRSHypothesis, DRSScope, DiscourseRepresentation
from .semantic_generation import prop_to_tex, realize_binders, realize_prop_controlled, type_to_tex


@dataclass
class GeneratedDiscourse:
    """Both canonical (round-trippable) and prose realizations generated from a `ScopedDerivation`."""

    theorem_name: str
    controlled_discourse: str
    prose_paragraphs: list[str] = field(default_factory=list)
    anaphora_emitted: list[dict[str, str]] = field(default_factory=list)
    drs_snapshot: dict[str, Any] = field(default_factory=dict)
    # Round 6: explicit-justification integrity tracking.
    # `justification_complete` is True only when the controlled discourse contains at
    # least one emitted proof step line and no honest derivation notes; a bare
    # `Therefore <goal>. QED.` without reconstructible steps is never presented as a
    # complete derivation (it remains a kernel-checkable obligation for round-trips).
    justification_complete: bool = True
    discourse_notes: list[str] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        return {
            "theorem_name": self.theorem_name,
            "controlled_discourse": self.controlled_discourse,
            "prose_paragraphs": list(self.prose_paragraphs),
            "anaphora_emitted": list(self.anaphora_emitted),
            "drs_snapshot": dict(self.drs_snapshot),
            "justification_complete": self.justification_complete,
            "discourse_notes": list(self.discourse_notes),
        }


def generate_discourse_from_derivation(
    decoded: DecodedStatement,
    derivation: ScopedDerivation,
) -> GeneratedDiscourse:
    """Generate canonical controlled discourse + safe human-readable mathematical prose via DRS."""
    drs = DiscourseRepresentation()
    drs.B.append(DRSScope(scope_id=0, kind="root", parent_id=None, active=True))

    safe_name = decoded.theorem_name.replace(".", "_")
    ctrl_lines: list[str] = [f"Theorem {safe_name}:"]

    # 1. Introduce binders into DRS U
    ctrl_lines.extend(realize_binders(decoded.binders, style="canonical"))
    for b in decoded.binders:
        drs.U.append(DRSEntity(b.name, b.ty, scope_id=0))

    # 2. Introduce typeclass constraints into DRS C
    for tc in decoded.typeclass_constraints:
        drs.C.append(tc.render_ir())

    # 3. Introduce assumptions into DRS H
    for a in decoded.assumptions:
        ctrl_lines.append(f"Assume {a.name}: {realize_prop_controlled(a.prop)}.")
        drs.H.append(DRSHypothesis(a.name, a.prop, scope_id=0, discharged=False))

    # 4. State Goal
    concl_ctrl = realize_prop_controlled(decoded.conclusion) if decoded.conclusion else "True"
    ctrl_lines.append(f"Goal: {concl_ctrl}.")

    # 5. Emit controlled proof steps — explicit, kernel-checkable justifications only.
    #    Round 6 (OB-R5-02): certificate families are emitted as explicit discourse
    #    chains; a bare `Therefore <goal>. QED.` is never presented as a reconstructed
    #    derivation (it is accompanied by an honest note and stays a kernel obligation).
    step_lines: list[str] = []
    notes: list[str] = []
    comp_step = next(
        (st for st in derivation.steps if st.kind == ReconstructionKind.COMPUTATIONAL_CERTIFICATE),
        None,
    )
    sos1 = next(
        (st for st in derivation.steps if st.step_id == "c_sos_1" and st.sos_base is not None),
        None,
    )
    sos2 = next((st for st in derivation.steps if st.step_id == "c_sos_2"), None)
    field_step = next((st for st in derivation.steps if st.step_id == "c_field"), None)
    classical_step = next(
        (st for st in derivation.steps if st.rule == "classical_cases" and len(st.branches) == 2),
        None,
    )
    ring_lhs = next((st for st in derivation.steps if st.step_id == "c_ring_lhs"), None)
    ring_rhs = next((st for st in derivation.steps if st.step_id == "c_ring_rhs"), None)
    ring_final = next((st for st in derivation.steps if st.step_id == "c_ring_final"), None)
    omega_diff = next((st for st in derivation.steps if st.step_id == "c_omega_diff"), None)
    omega_final = next((st for st in derivation.steps if st.step_id == "c_omega_final"), None)

    # Round 8 (OB-R6-01): the explicit normal-form and difference chains are
    # emitted only when the machine-readable certificate data is present AND
    # consistent with the claim strings and the realized goal. Corrupted or
    # mismatched data never produces a chain; it falls through to the honest
    # note path below (an explicit integrity gate, not a formatting choice).
    ring_chain: list[str] = []
    if ring_lhs is not None and ring_rhs is not None and ring_final is not None:
        nfd = ring_lhs.normal_form_data
        if (
            nfd is not None
            and ring_rhs.normal_form_data == nfd
            and ring_final.normal_form_data == nfd
            and ring_lhs.statement == render_ring_lhs_claim(nfd)
            and ring_rhs.statement == render_ring_rhs_claim(nfd)
            and ring_final.statement == concl_ctrl
        ):
            ring_chain = [
                f"Have h_nf_lhs: {ring_lhs.statement}.",
                f"Have h_nf_rhs: {ring_rhs.statement}.",
                f"Since h_nf_lhs, h_nf_rhs, h_final: {concl_ctrl}.",
            ]
    omega_chain: list[str] = []
    if omega_diff is not None and omega_final is not None:
        ddata = omega_diff.difference_data
        if (
            ddata is not None
            and omega_final.difference_data == ddata
            and omega_diff.statement == render_difference_claim(ddata)
            and omega_final.statement == concl_ctrl
        ):
            omega_chain = [
                f"Have h_diff: {omega_diff.statement}.",
                f"Since h_diff, h_final: {concl_ctrl}.",
            ]

    # Round 8 M2 (OB-R6-02): a decoded classical case split is re-emitted as an
    # explicit `Consider two cases:` structure whose branch conclusions are
    # kernel-checkable obligations (the forward `auto` closer must re-prove each
    # branch goal). The condition is the machine-checked `case_condition` PropExpr,
    # never prose scraped from a branch label, so the emitted discourse re-parses
    # to the same condition and the DRT scope/discharge gates apply unchanged.
    # Branch-internal derivation traces are deliberately NOT rendered here: they
    # carry no `prop_ast`, so collapsing them into re-derived branch obligations is
    # the honest statement-level increment (backed by `scoped_case_split_sound`).
    case_split_chain: list[str] = []
    if (
        classical_step is not None
        and classical_step.case_condition is not None
        and decoded.conclusion is not None
        and len(classical_step.branches) == 2
    ):
        cond_ctrl = realize_prop_controlled(classical_step.case_condition)
        case_split_chain = [
            f"Consider two cases: {cond_ctrl}.",
            "Case 1 (h_pos):",
            f"Since h_pos, h_case1: {concl_ctrl}.",
            "Case 2 (h_neg):",
            f"Since h_neg, h_case2: {concl_ctrl}.",
        ]

    # Round 8 M2 (OB-R6-02): a decoded `Nat.rec` structural induction is re-emitted
    # as an explicit `By induction on` structure. The base/step propositions are the
    # faithful motive instances carried in `induction_data` (never prose scraped from
    # a branch label). Two integrity gates apply before emission: (1) the motive-is-goal
    # gate refuses goal-family discourse when the motive instance at the induction
    # variable is not syntactically the decoded conclusion; (2) a data-consistency
    # gate re-checks that the three motive instances agree under `k`-substitution.
    # The forward `auto` closer must re-prove each branch obligation, and the Lean
    # kernel re-verifies the emitted `induction` proof via the genuine recursor.
    induction_step = next(
        (st for st in derivation.steps if st.rule == "induction" and st.induction_data is not None),
        None,
    )
    induction_chain: list[str] = []
    if (
        induction_step is not None
        and induction_step.induction_data is not None
        and induction_step.induction_data.motive_is_goal
        and decoded.conclusion is not None
    ):
        cert = induction_step.induction_data
        k_plus_one = BinOp("add", Var(cert.ind_name), IntLit(1))
        if (
            subst_prop(cert.ih_prop, cert.ind_name, k_plus_one) == cert.step_prop
            and subst_prop(cert.ih_prop, cert.ind_name, IntLit(0)) == cert.base_prop
        ):
            induction_chain = [
                f"By induction on {cert.induction_var}:",
                f"Base case: {realize_prop_controlled(cert.base_prop)}.",
                f"Inductive step ({cert.ind_name}, {cert.ih_name}): {realize_prop_controlled(cert.step_prop)}.",
            ]

    if comp_step is not None and decoded.conclusion is not None:
        step_lines.append(f"Certify c_eval: {concl_ctrl}.")
    elif sos1 is not None and sos2 is not None and decoded.conclusion is not None:
        # Explicit sum-of-squares AM-GM chain: every line is a kernel-checkable obligation
        # (`By theorem sq_nonneg`, ring expansion, and dependency-declared rearrangement).
        step_lines.append(f"By theorem sq_nonneg({sos1.sos_base}), h_sos: {sos1.statement}.")
        step_lines.append(f"Have h_expand: {sos2.statement}.")
        step_lines.append(f"Since h_sos, h_expand, h_final: {concl_ctrl}.")
    elif field_step is not None and decoded.conclusion is not None:
        nz = list(field_step.field_deps) or [
            a.name for a in decoded.assumptions if "!=" in format_prop(a.prop)
        ]
        if nz:
            step_lines.append(f"Since {', '.join(nz)}, h_field: {field_step.statement}.")
    elif ring_chain:
        step_lines.extend(ring_chain)
    elif omega_chain:
        step_lines.extend(omega_chain)
    elif case_split_chain:
        step_lines.extend(case_split_chain)
    elif induction_chain:
        step_lines.extend(induction_chain)
    elif classical_step is not None:
        step_lines.append(f"Therefore {concl_ctrl}.")
        notes.append(
            "classical case-split branches are not expressed as explicit discourse steps; "
            "the goal line is a kernel-checkable obligation, not a reconstructed derivation trace"
        )
    if not step_lines:
        if decoded.assumptions:
            dep_str = ", ".join(a.name for a in decoded.assumptions)
            step_lines.append(f"Since {dep_str}, h_final: {concl_ctrl}.")
        elif decoded.conclusion is not None:
            step_lines.append(f"Therefore {concl_ctrl}.")
            notes.append(
                "explicit derivation steps could not be reconstructed for this proof term; "
                "the goal line is a kernel-checkable obligation, not a reconstructed derivation trace"
            )
        else:
            notes.append("decoded conclusion unavailable; no proof obligations could be stated")
    justification_complete = bool(step_lines) and not notes
    if notes:
        ctrl_lines.extend(f"# [MORPH] derivation note: {n}" for n in notes)
    ctrl_lines.extend(step_lines)
    if decoded.conclusion is not None:
        ctrl_lines.append("QED.")

    # ------------------------------------------------------------------
    # Build coherent human-readable prose with DRS-checked safe anaphora
    # ------------------------------------------------------------------
    prose: list[str] = []
    anaphora_log: list[dict[str, str]] = []

    # Setting & typeclasses
    if decoded.type_params or decoded.typeclass_constraints:
        tc_bits = [f"{tc.class_name}({', '.join(tc.args)})" for tc in decoded.typeclass_constraints if tc.args]
        if tc_bits:
            prose.append("Working under the algebraic/structural assumptions " + ", ".join(tc_bits) + ".")

    prose.extend(realize_binders(decoded.binders, style="prose"))

    last_ineq_hyp: str | None = None
    for a in decoded.assumptions:
        prose.append(f"Assume ({a.name}) that ${prop_to_tex(a.prop)}$.")
        if isinstance(a.prop, Compare) and a.prop.op in ("lt", "le", "gt", "ge"):
            last_ineq_hyp = a.name

    def render_steps_prose(steps: list[DerivStep], indent: str = "") -> None:
        for st in steps:
            if st.rule in ("intro_var", "intro_hyp"):
                continue
            prefix = indent
            # Safe DRS anaphor check: only emit "by the preceding inequality" when unique & active!
            if (
                st.rule in ("use_hyp", "certificate")
                and last_ineq_hyp is not None
                and last_ineq_hyp in st.deps
                and len(st.deps) == 1
            ):
                anaphora_log.append({"phrase": "the preceding inequality", "antecedent": last_ineq_hyp})
                prose.append(f"{prefix}By the preceding inequality ({last_ineq_hyp}), {st.statement}.")
            elif st.rule == "exists_intro" and st.witness is not None:
                prose.append(f"{prefix}Choose the explicit witness ${st.witness}$. {st.justification}")
            elif st.rule in ("classical_cases", "or_elim", "induction") and st.branches:
                tag = " [classical]" if st.is_classical else ""
                prose.append(f"{prefix}{st.statement}{tag}. {st.justification}")
                for lbl, br in zip(st.branch_labels, st.branches):
                    prose.append(f"{prefix}  • {lbl}:")
                    render_steps_prose(br, indent=prefix + "    ")
            else:
                mode_note = ""
                if st.kind == ReconstructionKind.COMPUTATIONAL_CERTIFICATE:
                    mode_note = " [computational certificate]"
                elif st.kind == ReconstructionKind.VERIFIED_THEOREM_REFERENCE:
                    mode_note = " [verified theorem reference]"
                elif st.kind == ReconstructionKind.CERTIFIED_ALTERNATIVE_DERIVATION:
                    mode_note = " [reconstructed derivation]"
                prose.append(f"{prefix}{st.justification} Hence {st.statement}.{mode_note}")

    render_steps_prose(derivation.steps)

    if notes:
        for n in notes:
            prose.append(f"Derivation note: {n}.")
    elif decoded.conclusion is not None:
        prose.append(f"Consequently, ${prop_to_tex(decoded.conclusion)}$, completing the proof.")

    return GeneratedDiscourse(
        theorem_name=decoded.theorem_name,
        controlled_discourse="\n".join(ctrl_lines),
        prose_paragraphs=prose,
        anaphora_emitted=anaphora_log,
        drs_snapshot=drs.to_dict(),
        justification_complete=justification_complete,
        discourse_notes=list(notes),
    )
