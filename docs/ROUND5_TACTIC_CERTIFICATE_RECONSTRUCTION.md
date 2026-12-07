# MORPH Round 5 — Tactic Certificate Reconstruction

**Epistemic Status**: `IMPLEMENTED ALGORITHM` (`src/morph/reverse/certificate_decoder.py`)

## 1. Principle: Reconstruct Mathematical Arguments, Never Empty Tactic Slogans

Tactic proofs (`ring`, `nlinarith`, `linarith`, `omega`, `field_simp`, `norm_num`, `decide`, `positivity`, `grind`) elaborate into large kernel terms containing Horner-form certificates, Farkas combinations, or decidable evaluation witnesses. Rather than printing `"By ring"` and pretending it is a complete proof, `certificate_decoder.py` inspects kernel `proof_deps` (`detect_tactic_families`) and the decoded statement to construct honest mathematical steps explicitly tagged with `ReconstructionKind`:

| Kernel Evidence in `proof_deps` | Reconstructed Mathematical Explanation | Honest `ReconstructionKind` |
|---------------------------------|----------------------------------------|-----------------------------|
| `of_decide_eq_true` / `NormNum` (ground) | Exact rational/integer evaluation verified by Lean's decidable kernel evaluator | `COMPUTATIONAL_CERTIFICATE` |
| `sq_nonneg` / `mul_self_nonneg` on `2ab ≤ a² + b²` | (1) $0 \le (a - b)^2$ by nonnegativity of squares; (2) $(a - b)^2 = a^2 - 2ab + b^2$; (3) rearranging yields $2ab \le a^2 + b^2$ | `CERTIFIED_ALTERNATIVE_DERIVATION` |
| `Mathlib.Tactic.Ring` / `Ring.Horner` | Expanding both sides into canonical polynomial normal form in a commutative ring shows matching monomial coefficients | `CERTIFIED_ALTERNATIVE_DERIVATION` |
| `div_mul_cancel` / `mul_inv_cancel` | Clearing denominators using explicit nonzero assumption(s) reduces to field polynomial equality | `CERTIFIED_ALTERNATIVE_DERIVATION` |
| `Int.Linear.` / `Omega.` / `Lean.Grind` | Linear integer/rational combination of listed hypotheses | `CERTIFIED_ALTERNATIVE_DERIVATION` |
| Direct library lemmas (`extract_mathematical_lemmas`) | Explicit citation of verified Mathlib/Lean theorems (plumbing like `.toAdd`, `instHAdd` filtered out) | `VERIFIED_THEOREM_REFERENCE` |
| Unavailable proof body (`has_value = False`) | Preserved as external verified opaque reference (never fabricated) | `VERIFIED_THEOREM_REFERENCE` |
| Unreconstructible opaque tactic kernel term | Explicitly marked partial without inventing fake history | `PARTIAL_EXPLANATION` |

## 2. Explicit Epistemic Honesty
MORPH **never** labels a `CERTIFIED_ALTERNATIVE_DERIVATION` as `EXACT_TRACE_RECONSTRUCTION`: when tactic elaboration erases the author's original proof script, the reconstructed mathematical derivation is explicitly marked as an alternative derivation backed by the verified Lean proof.
