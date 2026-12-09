-- source fingerprint: 4ae8544aad004142869cdec428336c1a2a2244f3bbc2b0f3f6b6a631d00a5851
-- morph statement hash: 25b4ae7dfd8ef1a20fc95033444f6931e200ecc58e36d17f9665985e671d68d1
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

namespace MorphGenerated

theorem square_of_difference (a : ℝ) (b : ℝ) : (((a - b) ^ 2) = (((a ^ 2) - ((2 * a) * b)) + (b ^ 2))) := by
  have h_therefore_1 : (((a - b) ^ 2) = (((a ^ 2) - ((2 * a) * b)) + (b ^ 2))) := by
    ring
  exact h_therefore_1

#check @square_of_difference
#print axioms square_of_difference

theorem square_of_difference_stmt_iff : ((∀ (a : ℝ), (∀ (b : ℝ), (((a - b) ^ 2) = (((a ^ 2) - ((2 * a) * b)) + (b ^ 2)))))) ↔ ((∀ (a : ℝ), (∀ (b : ℝ), (((a - b) ^ 2) = (((a ^ 2) - ((2 * a) * b)) + (b ^ 2)))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
