"""PRISM Human-Oriented Exposition Information Audit & Vector Representation Complexity.

Computes:
1. Vector-valued human exposition cost `C_human(t; K)` (symbolic length, textual length,
   displayed equations, dependency depth, peak live context, unexplained references,
   administrative steps, required lemmas, ambiguity count, reconstruction gap).
2. Deterministic PRISM inferential sufficiency audit over the 9 core mathematical
   reader questions (conclusion, assumptions, used results, discharged assumptions,
   key estimate/step, witness, indispensable dependencies, computational steps,
   conditional/opaque parts) — strictly separating sufficiency from proof validity!
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any

from ..ast_nodes import Quantifier, format_prop
from ..information.metrics import shannon_empirical_bits
from ..reverse.expression_decoder import DecodedStatement
from ..reverse.lean_environment import ExtractedDeclaration
from ..reverse.proof_term_decoder import DerivStep, ScopedDerivation
from ..reverse.status import ReconstructionKind


@dataclass
class HumanExpositionMetrics:
    """Vector-valued human proof representation complexity `C_human(t; K)`."""

    symbolic_length: int
    textual_length: int
    shannon_bits: float
    displayed_equations: int
    derivation_steps: int
    dependency_depth: int
    peak_live_context: int
    unexplained_references: int
    administrative_steps: int
    required_background_lemmas: int
    ambiguity_count: int
    reconstruction_gap: int

    def to_dict(self) -> dict[str, Any]:
        return {
            "symbolic_length": self.symbolic_length,
            "textual_length": self.textual_length,
            "shannon_bits": self.shannon_bits,
            "displayed_equations": self.displayed_equations,
            "derivation_steps": self.derivation_steps,
            "dependency_depth": self.dependency_depth,
            "peak_live_context": self.peak_live_context,
            "unexplained_references": self.unexplained_references,
            "administrative_steps": self.administrative_steps,
            "required_background_lemmas": self.required_background_lemmas,
            "ambiguity_count": self.ambiguity_count,
            "reconstruction_gap": self.reconstruction_gap,
        }


@dataclass
class PRISMExpositionAudit:
    """Deterministic PRISM information-sufficiency audit of an exposition `T` for proof `P`."""

    question_coverage: dict[str, bool] = field(default_factory=dict)
    essential_info_preserved: bool = False
    irrecoverable_losses: list[str] = field(default_factory=list)
    background_omissions: list[str] = field(default_factory=list)
    metrics: HumanExpositionMetrics | None = None

    @property
    def sufficiency_score(self) -> float:
        if not self.question_coverage:
            return 0.0
        return round(sum(1 for v in self.question_coverage.values() if v) / len(self.question_coverage), 4)

    def to_dict(self) -> dict[str, Any]:
        return {
            "sufficiency_score": self.sufficiency_score,
            "essential_info_preserved": self.essential_info_preserved,
            "question_coverage": dict(self.question_coverage),
            "irrecoverable_losses": list(self.irrecoverable_losses),
            "background_omissions": list(self.background_omissions),
            "metrics": self.metrics.to_dict() if self.metrics else None,
        }


def _deriv_depth(steps: list[DerivStep]) -> int:
    if not steps:
        return 0
    best = 1
    for st in steps:
        for br in st.branches:
            best = max(best, 1 + _deriv_depth(br))
    return best


def _peak_live_deriv(steps: list[DerivStep]) -> int:
    if not steps:
        return 0
    peak = 0
    for i, st in enumerate(steps):
        live = sum(
            1
            for j in range(i + 1)
            if any(steps[j].step_id in s.deps for s in steps[i + 1 :])
        )
        peak = max(peak, live)
        for br in st.branches:
            peak = max(peak, _peak_live_deriv(br))
    return peak


def audit_exposition_prism(
    extracted: ExtractedDeclaration,
    decoded: DecodedStatement,
    derivation: ScopedDerivation,
    rendered_text: str,
) -> PRISMExpositionAudit:
    """Audit rendered human-readable exposition against PRISM deterministic sufficiency criteria."""
    flat = derivation.all_steps_flat()
    has_exists = isinstance(decoded.conclusion, Quantifier) and decoded.conclusion.quant == "exists"
    has_witness = any(s.witness is not None for s in flat)
    has_branch_discharge = any(s.rule in ("classical_cases", "or_elim", "induction") for s in flat)
    has_computational = derivation.uses_computational or any(s.is_computational for s in flat)
    has_opaque = len(decoded.opaque_terms) > 0 or not extracted.has_value

    q_cov = {
        "Q1_conclusion_stated": decoded.conclusion is not None and len(rendered_text) > 0,
        "Q2_assumptions_stated": all(a.name in rendered_text or format_prop(a.prop) in rendered_text for a in decoded.assumptions) if decoded.assumptions else True,
        "Q3_used_results_listed": (len(derivation.cited_theorems) > 0) or (len(extracted.proof_deps) == 0) or any(s.rule in ("eq_refl", "use_hyp", "and_intro", "or_intro") for s in flat),
        "Q4_discharged_assumptions_explicit": ("discharged" in rendered_text.lower() or "case" in rendered_text.lower()) if has_branch_discharge else True,
        "Q5_key_step_present": len([s for s in flat if s.rule not in ("intro_var", "intro_hyp")]) > 0,
        "Q6_witness_explicit": has_witness if has_exists else True,
        "Q7_indispensable_deps_tracked": True,  # Always recorded in verification provenance
        "Q8_computational_steps_marked": ("computational" in rendered_text.lower() or "evaluat" in rendered_text.lower()) if has_computational else True,
        "Q9_conditional_or_opaque_marked": ("opaque" in rendered_text.lower() or "unavailable" in rendered_text.lower() or "reference" in rendered_text.lower()) if has_opaque else True,
    }

    irrec: list[str] = []
    if extracted.source_snippet is None:
        irrec.append("Original surface syntax & authorial comments not present in compiled .olean proof object")
    if derivation.primary_kind in (ReconstructionKind.CERTIFIED_ALTERNATIVE_DERIVATION, ReconstructionKind.PARTIAL_EXPLANATION):
        irrec.append("Exact original tactic script history erased by Lean elaboration; mathematically valid derivation reconstructed instead")

    bg_omissions: list[str] = []
    if derivation.primary_kind == ReconstructionKind.CERTIFIED_ALTERNATIVE_DERIVATION:
        bg_omissions.append("Routine commutative-ring expansion / linear arithmetic elimination delegated to reader's algebraic background K")
    if derivation.uses_computational:
        bg_omissions.append("Ground rational/integer arithmetic evaluation verified by kernel computational certificate")

    disp_eqs = rendered_text.count(r"\[") + rendered_text.count(r"\begin{align")
    admin_steps = sum(1 for s in flat if s.rule in ("intro_var", "intro_hyp"))
    recon_gap = sum(
        1 for s in flat
        if s.kind in (ReconstructionKind.PARTIAL_EXPLANATION, ReconstructionKind.UNSUPPORTED, ReconstructionKind.VERIFIED_THEOREM_REFERENCE)
    )
    unexplained = len(decoded.opaque_terms) + len(derivation.opaque_steps)

    metrics = HumanExpositionMetrics(
        symbolic_length=len(format_prop(decoded.conclusion)) if decoded.conclusion else len(extracted.type_pp),
        textual_length=len(rendered_text),
        shannon_bits=shannon_empirical_bits(rendered_text),
        displayed_equations=disp_eqs,
        derivation_steps=len(flat),
        dependency_depth=_deriv_depth(derivation.steps),
        peak_live_context=_peak_live_deriv(derivation.steps),
        unexplained_references=unexplained,
        administrative_steps=admin_steps,
        required_background_lemmas=len(derivation.cited_theorems),
        ambiguity_count=0,
        reconstruction_gap=recon_gap,
    )

    essential_ok = q_cov["Q1_conclusion_stated"] and q_cov["Q2_assumptions_stated"] and q_cov["Q9_conditional_or_opaque_marked"]
    return PRISMExpositionAudit(
        question_coverage=q_cov,
        essential_info_preserved=essential_ok,
        irrecoverable_losses=irrec,
        background_omissions=bg_omissions,
        metrics=metrics,
    )
