-- source fingerprint: 14a5ef1766a1b8f20dfbe72f70e07196386ff9b370c68b0e874eb5c1015b9472
-- morph statement hash: 4ce194f5af4038db0237095fa49aa0c78986013dbb1329d5a88a4788f7bc10b4
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

namespace MorphGenerated

theorem square_of_sum (a : ℝ) (b : ℝ) : (((a + b) ^ 2) = (((a ^ 2) + ((2 * a) * b)) + (b ^ 2))) := by
  have h_therefore_1 : (((a + b) ^ 2) = (((a ^ 2) + ((2 * a) * b)) + (b ^ 2))) := by
    ring
  exact h_therefore_1

#check @square_of_sum
#print axioms square_of_sum

theorem square_of_sum_stmt_iff : ((∀ (a : ℝ), (∀ (b : ℝ), (((a + b) ^ 2) = (((a ^ 2) + ((2 * a) * b)) + (b ^ 2)))))) ↔ ((∀ (a : ℝ), (∀ (b : ℝ), (((a + b) ^ 2) = (((a ^ 2) + ((2 * a) * b)) + (b ^ 2)))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
