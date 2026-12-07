import MorphRuntime

/-!
# MORPH Justification Preservation (`MorphJustification`)

Round 6 metatheory for the justification-preserving reverse-compilation
milestone (OB-R5-02 closure).

This module mechanizes the mathematical content of the explicit
controlled-discourse chains that the reverse compiler emits for the
sum-of-squares AM-GM certificate fragment:

    By theorem sq_nonneg(a - b), h_sos: 0 <= (a - b)^2.
    Have h_expand: (a - b)^2 = a^2 - 2*a*b + b^2.
    Since h_sos, h_expand, h_final: 2*a*b <= a^2 + b^2.

- **J1** proves the emitted inference is sound *and premise-driven*: the two
  explicit premises imply the emitted goal in any ordered field, via an
  explicit `sub_nonneg` rearrangement (inferential preservation).
- **J2** proves the emitted premises are themselves kernel theorems, so the
  reconstruction is never vacuous: every intermediate claim of the chain is
  discharged by `MorphRuntime`.
- **J3** proves by explicit kernel-checked counterexample that the structural
  (rather than substring) fragment gate is mathematically necessary: a loose
  match would attach the premise `0 <= (x - y)^2` to the unrelated goal
  `2*x <= y^2 + z^2`, which does not follow.

No `sorry`, no `admit`, and no custom axioms are permitted in this module.
-/

namespace Morph
namespace Just

section Chain

variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
  [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

omit [Std.LawfulOrderLT R] in
/-- **Theorem J1 (inferential preservation of the emitted SOS chain).**
Given the explicit discourse premises `h_sos : 0 ≤ (a - b)^2` and
`h_expand : (a - b)^2 = a^2 - 2*a*b + b^2`, the emitted conclusion
`2*a*b ≤ a^2 + b^2` follows in any ordered field. The proof is a direct
premise-driven rearrangement through `sub_nonneg`, not an unconditional
tactic closure: every emitted premise is genuinely used. -/
theorem sos_chain_inference_preserving
    (a b : R)
    (h_sos : (0 : R) ≤ (a - b) ^ 2)
    (h_expand : (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2) :
    2 * a * b ≤ a ^ 2 + b ^ 2 := by
  have h1 : (0 : R) ≤ a ^ 2 - 2 * a * b + b ^ 2 := by
    rw [← h_expand]
    exact h_sos
  have h2 : a ^ 2 - 2 * a * b + b ^ 2 = (a ^ 2 + b ^ 2) - 2 * a * b := by
    grind
  have h3 : (0 : R) ≤ (a ^ 2 + b ^ 2) - 2 * a * b := by
    rw [← h2]
    exact h1
  exact Lean.Grind.OrderedAdd.sub_nonneg_iff.mp h3

/-- **Theorem J2 (the emitted premises are kernel-discharged).**
Both premises of the emitted chain are themselves theorems of `MorphRuntime`
(`sq_nonneg`, `sub_sq_expand`), so the reconstruction never depends on an
undischarged intermediate claim. -/
theorem chain_premises_kernel_discharged (a b : R) :
    (0 : R) ≤ (a - b) ^ 2 ∧ (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2 :=
  ⟨Morph.sq_nonneg (a - b), Morph.sub_sq_expand a b⟩

end Chain

section Necessity

/-- **Theorem J3 (the structural fragment gate is necessary).**
There exist concrete integers `x`, `y`, `z` such that the loose (substring-
style) fragment premise `0 ≤ (x - y)^2` holds while the unrelated goal
`2*x ≤ y^2 + z^2` fails. A reconstruction that emitted the SOS chain for a
goal outside the structurally matched `2*a*b ≤ a^2 + b^2` fragment would
therefore fabricate a non-inferential derivation; the Round 6 structural
gate prevents exactly this. -/
theorem loose_fragment_not_inferential :
    ∃ (x y z : Int), (0 : Int) ≤ (x - y) ^ 2 ∧ ¬ (2 * x ≤ y ^ 2 + z ^ 2) :=
  ⟨(5 : Int), (1 : Int), (1 : Int),
    Morph.int_sq_nonneg ((5 : Int) - (1 : Int)), by decide⟩

end Necessity

end Just
end Morph