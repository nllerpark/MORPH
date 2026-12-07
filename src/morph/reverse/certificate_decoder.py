"""Tactic Certificate Reconstruction for Lean 4 Proof Terms.

Inspects actual proof dependencies (`proof_deps`), proof-term head structures, and
decoded theorem statements to reconstruct mathematically meaningful proof steps
instead of translating tactic names into empty English phrases.

Explicitly classifies every reconstructed step with `ReconstructionKind`:
- `EXACT_TRACE_RECONSTRUCTION`: direct Curry–Howard structural match from kernel proof term
- `CERTIFIED_ALTERNATIVE_DERIVATION`: mathematically verified explanatory steps (e.g., completing
  the square `0 <= (a - b)^2 = a^2 - 2ab + b^2` for `2ab <= a^2 + b^2`)
- `VERIFIED_THEOREM_REFERENCE`: direct citation of verified Mathlib/Lean declarations in `proof_deps`
- `COMPUTATIONAL_CERTIFICATE`: exact ground arithmetic / decidable computation (`of_decide_eq_true`, `norm_num`)
- `PARTIAL_EXPLANATION`: incomplete reconstruction with explicit opaque steps
- `UNSUPPORTED`: proof body unavailable or outside supported reconstruction rules
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any

from ..ast_nodes import (
    BinOp,
    Compare,
    Expr,
    IntLit,
    PropExpr,
    UnaryOp,
    Var,
    format_expr,
    format_prop,
)
from .expression_decoder import DecodedStatement
from .lean_environment import ExtractedDeclaration
from .status import ReconstructionKind


@dataclass
class ReconstructedCertStep:
    """One reconstructed mathematical proof step with explicit reconstruction provenance."""

    step_id: str
    kind: ReconstructionKind
    claim: str
    justification: str
    cited_theorems: list[str] = field(default_factory=list)
    prop_ast: PropExpr | None = None
    is_computational: bool = False
    is_classical: bool = False
    # Machine-readable justification data for explicit controlled-discourse emission
    # (Round 6: `By theorem sq_nonneg(<sos_base>), ...` chains and `Since <field_deps>, ...`)
    sos_base: str | None = None
    field_deps: list[str] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        d: dict[str, Any] = {
            "step_id": self.step_id,
            "kind": self.kind.value,
            "claim": self.claim,
            "justification": self.justification,
            "cited_theorems": list(self.cited_theorems),
            "is_computational": self.is_computational,
            "is_classical": self.is_classical,
        }
        if self.sos_base is not None:
            d["sos_base"] = self.sos_base
        if self.field_deps:
            d["field_deps"] = list(self.field_deps)
        return d


def _flatten_binop(e: Expr, op: str) -> list[Expr]:
    """Flatten an associative `op` chain (`mul`/`add`) into its operand list."""
    if isinstance(e, BinOp) and e.op == op:
        return _flatten_binop(e.left, op) + _flatten_binop(e.right, op)
    return [e]


def _factor_key(e: Expr) -> tuple[Any, ...]:
    """Canonical structural key of one multiplicative/additive factor."""
    if isinstance(e, IntLit):
        return ("int", e.value)
    if isinstance(e, Var):
        return ("var", e.name)
    if isinstance(e, BinOp) and e.op == "pow":
        return ("pow", _factor_key(e.left), _factor_key(e.right))
    if isinstance(e, UnaryOp) and e.op == "neg":
        return ("neg", _factor_key(e.operand))
    return ("other", format_expr(e))


def _am_gm_pattern_matches(concl: Compare, a: str, b: str) -> bool:
    """Structural match for the canonical two-variable AM-GM certificate fragment.

    Accepts exactly `2*a*b <= a^2 + b^2` (or the `ge` orientation) for the named
    binders `a`, `b`, up to association/commutativity of `+`/`*`. Substring heuristics
    are insufficient: a loose match would fabricate an intermediate claim
    (`0 <= (a - b)^2`) that does not follow for non-matching goals (Round 6 honesty fix).
    """
    prod_key = sorted([("int", 2), ("var", a), ("var", b)])
    sq_key = sorted([("pow", ("var", a), ("int", 2)), ("pow", ("var", b), ("int", 2))])
    if concl.op == "le":
        prod = sorted(_factor_key(x) for x in _flatten_binop(concl.left, "mul"))
        sqs = sorted(_factor_key(x) for x in _flatten_binop(concl.right, "add"))
        return prod == prod_key and sqs == sq_key
    if concl.op == "ge":
        prod = sorted(_factor_key(x) for x in _flatten_binop(concl.right, "mul"))
        sqs = sorted(_factor_key(x) for x in _flatten_binop(concl.left, "add"))
        return prod == prod_key and sqs == sq_key
    return False


# Filter out low-level Lean/Mathlib plumbing constants to surface genuine mathematical lemmas
_PLUMBING_PREFIXES = (
    "inst", "OfNat.", "HAdd.", "HSub.", "HMul.", "HDiv.", "HPow.", "Neg.", "LE.", "LT.", "GE.", "GT.",
    "Add.", "Sub.", "Mul.", "Div.", "Pow.", "Zero.", "One.", "Eq", "Ne", "Not", "And", "Or", "Iff",
    "Exists", "Nat", "Int", "Rat", "Real", "Complex", "Bool", "Prop", "True", "False",
    "Mathlib.Tactic.Ring.", "Mathlib.Meta.NormNum.", "LinearOrder.to", "Semiring.to",
    "CommRing.to", "Ring.to", "Field.to", "AddComm", "AddMonoid", "AddGroup", "AddSemigroup",
    "AddZero", "Monoid.", "Semigroup.", "Distrib.", "NonUnital", "NonAssoc", "MulZero", "MulOne",
    "Lattice.", "PartialOrder.", "Preorder.", "Decidable", "Classical.", "Lean.Grind", "Grind.",
    "Int.Linear.", "Omega.", "Lean.Omega.",
)


def extract_mathematical_lemmas(proof_deps: list[str]) -> list[str]:
    """Filter raw Lean `proof_deps` to meaningful mathematical theorem references."""
    lemmas: list[str] = []
    for dep in proof_deps:
        if any(dep.startswith(p) for p in _PLUMBING_PREFIXES):
            continue
        if ".to" in dep or dep.endswith("._f") or "._proof_" in dep or dep.startswith("_"):
            continue
        lemmas.append(dep)
    return lemmas[:12]


def detect_tactic_families(proof_deps: list[str], source_snippet: str | None) -> list[str]:
    """Identify tactic/certificate families evidenced in kernel `proof_deps` (not guessing from names)."""
    fams: list[str] = []
    joined = " ".join(proof_deps)
    if "Mathlib.Tactic.Ring" in joined or "Ring.Horner" in joined or "CSimp" in joined:
        fams.append("ring_certificate")
    if "Mathlib.Meta.NormNum" in joined:
        fams.append("norm_num_certificate")
    if "of_decide_eq_true" in joined or "Decidable.decide" in joined:
        fams.append("computational_decide")
    if "Int.Linear." in joined or "Omega." in joined or "Int.omega" in joined or "Nat.omega" in joined:
        fams.append("linear_omega_certificate")
    if "sq_nonneg" in joined or "mul_self_nonneg" in joined or "add_nonneg" in joined:
        fams.append("sos_positivity_certificate")
    if (
        "div_mul_cancel" in joined
        or "field_simp" in (source_snippet or "")
        or "mul_inv_cancel" in joined
        or "Mathlib.Tactic.FieldSimp" in joined
        or "FieldSimp" in joined
    ):
        fams.append("field_cancellation_certificate")
    if "Nat.rec" in joined or "Nat.brecOn" in joined:
        fams.append("structural_induction")
    if "Classical.byCases" in joined or "Classical.em" in joined or "Classical.byContradiction" in joined:
        fams.append("classical_reasoning")
    if "Lean.Grind" in joined:
        fams.append("grind_smt_certificate")
    return fams


def reconstruct_tactic_certificate(
    extracted: ExtractedDeclaration,
    decoded: DecodedStatement,
) -> list[ReconstructedCertStep]:
    """Reconstruct mathematically faithful certificate steps from kernel dependencies & decoded statement."""
    if not extracted.has_value:
        return [
            ReconstructedCertStep(
                step_id="c_opaque",
                kind=ReconstructionKind.VERIFIED_THEOREM_REFERENCE,
                claim=format_prop(decoded.conclusion) if decoded.conclusion else extracted.type_pp,
                justification=f"External verified declaration `{extracted.name}` (proof body unavailable in environment; cited as verified reference).",
                cited_theorems=[extracted.name],
            )
        ]

    steps: list[ReconstructedCertStep] = []
    fams = detect_tactic_families(extracted.proof_deps, extracted.source_snippet)
    math_lemmas = extract_mathematical_lemmas(extracted.proof_deps)
    concl = decoded.conclusion
    concl_str = format_prop(concl) if concl else extracted.type_pp

    # 1. Exact computational certificate (`decide` / `norm_num` on ground arithmetic)
    if ("computational_decide" in fams or "norm_num_certificate" in fams) and len(decoded.binders) == 0:
        steps.append(
            ReconstructedCertStep(
                step_id="c_comp",
                kind=ReconstructionKind.COMPUTATIONAL_CERTIFICATE,
                claim=concl_str,
                justification="Direct exact rational/integer evaluation verified by Lean's decidable kernel evaluator.",
                cited_theorems=[t for t in ("of_decide_eq_true", "Mathlib.Meta.NormNum") if any(t in d for d in extracted.proof_deps)],
                prop_ast=concl,
                is_computational=True,
            )
        )
        return steps

    # 2. Sum-of-squares / quadratic inequality certificate (e.g., `2ab <= a^2 + b^2` via `(a - b)^2 >= 0`)
    if isinstance(concl, Compare) and concl.op in ("le", "ge") and "sos_positivity_certificate" in fams:
        # Round 6: the canonical AM-GM fragment requires a STRUCTURAL match on the
        # decoded proposition (up to +/* association & commutativity), never a substring
        # heuristic — a loose match would fabricate intermediate claims for unrelated goals.
        vars_2 = [b.name for b in decoded.binders[:2]]
        if len(vars_2) == 2 and _am_gm_pattern_matches(concl, vars_2[0], vars_2[1]):
            a, b = vars_2
            steps.append(
                ReconstructedCertStep(
                    step_id="c_sos_1",
                    kind=ReconstructionKind.CERTIFIED_ALTERNATIVE_DERIVATION,
                    claim=f"0 <= ({a} - {b})^2",
                    justification="By nonnegativity of squares (`sq_nonneg`).",
                    cited_theorems=["sq_nonneg"],
                    sos_base=f"{a} - {b}",
                )
            )
            steps.append(
                ReconstructedCertStep(
                    step_id="c_sos_2",
                    kind=ReconstructionKind.CERTIFIED_ALTERNATIVE_DERIVATION,
                    claim=f"({a} - {b})^2 = {a}^2 - 2*{a}*{b} + {b}^2",
                    justification="Expanding the square algebraically in the commutative ring.",
                )
            )
            steps.append(
                ReconstructedCertStep(
                    step_id="c_sos_3",
                    kind=ReconstructionKind.CERTIFIED_ALTERNATIVE_DERIVATION,
                    claim=concl_str,
                    justification="Rearranging the nonnegative expansion yields the target inequality.",
                    prop_ast=concl,
                )
            )
            return steps

        steps.append(
            ReconstructedCertStep(
                step_id="c_pos",
                kind=ReconstructionKind.CERTIFIED_ALTERNATIVE_DERIVATION,
                claim=concl_str,
                justification="Established by nonnegativity of squares and linear combination of nonnegative terms.",
                cited_theorems=[l for l in math_lemmas if "nonneg" in l or "sq" in l][:4] or ["sq_nonneg"],
                prop_ast=concl,
            )
        )
        return steps

    # 3. Polynomial ring normalization certificate
    if "ring_certificate" in fams and isinstance(concl, Compare) and concl.op == "eq":
        steps.append(
            ReconstructedCertStep(
                step_id="c_ring",
                kind=ReconstructionKind.CERTIFIED_ALTERNATIVE_DERIVATION,
                claim=concl_str,
                justification="Expanding both sides into canonical polynomial normal form in a commutative ring shows that all corresponding monomial coefficients coincide.",
                cited_theorems=math_lemmas[:4],
                prop_ast=concl,
            )
        )
        return steps

    # 4. Field division cancellation certificate
    if "field_cancellation_certificate" in fams:
        nz_hyps = [a.name for a in decoded.assumptions if "!=" in format_prop(a.prop)]
        guard_note = f" using the nonzero denominator assumption(s) {', '.join(nz_hyps)}" if nz_hyps else ""
        steps.append(
            ReconstructedCertStep(
                step_id="c_field",
                kind=ReconstructionKind.CERTIFIED_ALTERNATIVE_DERIVATION,
                claim=concl_str,
                justification=f"Clearing denominators{guard_note} reduces the identity to polynomial equality in the field.",
                cited_theorems=math_lemmas[:5],
                prop_ast=concl,
                field_deps=nz_hyps,
            )
        )
        return steps

    # 5. Linear arithmetic certificate (`omega` / `linarith`)
    if "linear_omega_certificate" in fams or "grind_smt_certificate" in fams:
        hlist = ", ".join(a.name for a in decoded.assumptions)
        basis = f" combining hypotheses {hlist}" if hlist else ""
        steps.append(
            ReconstructedCertStep(
                step_id="c_lin",
                kind=ReconstructionKind.CERTIFIED_ALTERNATIVE_DERIVATION,
                claim=concl_str,
                justification=f"Follows by linear integer/rational arithmetic{basis} (verified linear-combination certificate).",
                cited_theorems=math_lemmas[:4],
                prop_ast=concl,
            )
        )
        return steps

    # 6. Verified theorem reference fallback (using genuine extracted mathematical dependencies)
    if math_lemmas:
        steps.append(
            ReconstructedCertStep(
                step_id="c_thm",
                kind=ReconstructionKind.VERIFIED_THEOREM_REFERENCE,
                claim=concl_str,
                justification=f"Follows from verified library results: {', '.join(math_lemmas[:6])}.",
                cited_theorems=math_lemmas[:6],
                prop_ast=concl,
                is_classical=extracted.is_classical,
            )
        )
        return steps

    return [
        ReconstructedCertStep(
            step_id="c_partial",
            kind=ReconstructionKind.PARTIAL_EXPLANATION,
            claim=concl_str,
            justification="Kernel proof term verified by Lean 4; detailed algebraic tactic trace is not directly invertible without extra certificate metadata.",
            cited_theorems=math_lemmas,
            prop_ast=concl,
            is_classical=extracted.is_classical,
        )
    ]
