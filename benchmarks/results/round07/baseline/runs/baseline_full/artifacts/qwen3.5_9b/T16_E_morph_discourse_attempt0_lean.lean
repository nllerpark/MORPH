-- source fingerprint: 7ea5586e9f7b110f28ea2146ada187f98e15ee2c64e08d4767f9438c49867cb8
-- morph statement hash: 497d6c97ba55eccd0d423eb50a8fadab785a515580ace6537b5a8aff463b94f3
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem rational_sum_common_denominator (a : Rat) (b : Rat) (c : Rat) (h1 : (c ≠ 0)) : (((a / c) + (b / c)) = ((a + b) / c)) := by
  have h_therefore_1 : (((a / c) + (b / c)) = ((a + b) / c)) := by
    field_simp <;> ring
  exact h_therefore_1

#check @rational_sum_common_denominator
#print axioms rational_sum_common_denominator

theorem rational_sum_common_denominator_stmt_iff : ((∀ (a : Rat), (∀ (b : Rat), (∀ (c : Rat), ((c ≠ 0) → (((a / c) + (b / c)) = ((a + b) / c))))))) ↔ ((∀ (a : Rat), (∀ (b : Rat), (∀ (c : Rat), ((c ≠ 0) → (((a / c) + (b / c)) = ((a + b) / c))))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
