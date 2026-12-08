import MorphRuntime

/-!
# MORPH Arithmetic Certificate Metatheory (`MorphArithmetic`)

Round 8 metatheory for the M1 arithmetic certificate-reconstruction
milestone (OB-R6-01 closure).

The reverse compiler emits two statement-driven arithmetic certificate
families, each with an explicit mathematical derivation rather than an
opaque tactic reference:

1. **Ring normal-form chain** (hypothesis-free equations over
   `Int`/`Rat`/`Real`/`Complex` binders): both sides are normalized to
   integer-coefficient polynomials `L = N` and `R = N`, and the goal
   `L = R` is concluded by transitivity of equality.

2. **Linear difference certificate** (hypothesis-free relational goals
   over `Int` binders): the constant difference `R - L = c` is computed,
   orientation-checked against the goal relation, and the goal follows
   from `c` by the corresponding integer arithmetic lemma below.

- **J4** (`normal_form_chain_sound`) mechanizes the inference rule behind
  family 1 in full generality: any two terms equal to a common normal form
  are equal. The proof is the explicit equality-chain composition
  `Eq.trans h1 (Eq.symm h2)`; no tactic closes the goal.
- **J5** (`difference_certificate_lt/le/gt/ge/eq/ne`) mechanizes the
  orientation table behind family 1-free relational goals on `Int`: given
  the explicitly computed difference `b - a = c`, each relation follows
  from the corresponding sign condition on `c`.

These metatheorems certify the *inference rules* the compiler emits; they
do not claim recovery of any tactic's internal execution history. The
reconstructed derivations are labeled
`CERTIFIED_ALTERNATIVE_DERIVATION` accordingly.

No `sorry`, no `admit`, and no custom axioms are permitted in this module.
-/

namespace Morph
namespace Arithmetic

/-- **Theorem J4 (soundness of the emitted ring normal-form chain).**
If both sides of a goal normalize to the same polynomial normal form —
witnessed explicitly here by the premises `h1 : L = N` and `h2 : R = N` —
then `L = R`. The proof is the direct equality-chain composition
`Eq.trans h1 (Eq.symm h2)`; no tactic is invoked. -/
theorem normal_form_chain_sound {α : Type} (L R N : α)
    (h1 : L = N) (h2 : R = N) : L = R :=
  Eq.trans h1 (Eq.symm h2)

section DifferenceInt

variable (a b c : Int)

/-- **Theorem J5-lt (orientation of a positive difference certificate).**
For integers, `b - a = c` and `0 < c` together imply `a < b`. -/
theorem difference_certificate_lt (h1 : b - a = c) (h2 : 0 < c) : a < b := by
  omega

/-- **Theorem J5-le (orientation of a nonnegative difference certificate).**
For integers, `b - a = c` and `0 ≤ c` together imply `a ≤ b`. -/
theorem difference_certificate_le (h1 : b - a = c) (h2 : 0 ≤ c) : a ≤ b := by
  omega

/-- **Theorem J5-gt (orientation of a negative difference certificate).**
For integers, `b - a = c` and `c < 0` together imply `b < a`. -/
theorem difference_certificate_gt (h1 : b - a = c) (h2 : c < 0) : b < a := by
  omega

/-- **Theorem J5-ge (orientation of a nonpositive difference certificate).**
For integers, `b - a = c` and `c ≤ 0` together imply `b ≤ a`. -/
theorem difference_certificate_ge (h1 : b - a = c) (h2 : c ≤ 0) : b ≤ a := by
  omega

/-- **Theorem J5-eq (orientation of a zero difference certificate).**
For integers, `b - a = c` and `c = 0` together imply `a = b`. -/
theorem difference_certificate_eq (h1 : b - a = c) (h2 : c = 0) : a = b := by
  omega

/-- **Theorem J5-ne (orientation of a nonzero difference certificate).**
For integers, `b - a = c` and `c ≠ 0` together imply `a ≠ b`. -/
theorem difference_certificate_ne (h1 : b - a = c) (h2 : c ≠ 0) : a ≠ b := by
  omega

end DifferenceInt

end Arithmetic
end Morph
