-- source fingerprint: 527ad8213a19eff2d75fa175b24b093406e6f41bdecc8015cdf25e9efadfc1ac
-- morph statement hash: 2388243cd15990248dba73b9cccbc5bc20cc7ee564b03cdf6096839c94e8d407
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

namespace MorphGenerated

theorem difference_of_squares (a : ℝ) (b : ℝ) : (((a + b) * (a - b)) = ((a ^ 2) - (b ^ 2))) := by
  have h_therefore_1 : (((a + b) * (a - b)) = ((a ^ 2) - (b ^ 2))) := by
    ring
  exact h_therefore_1

#check @difference_of_squares
#print axioms difference_of_squares

theorem difference_of_squares_stmt_iff : ((∀ (a : ℝ), (∀ (b : ℝ), (((a + b) * (a - b)) = ((a ^ 2) - (b ^ 2)))))) ↔ ((∀ (a : ℝ), (∀ (b : ℝ), (((a + b) * (a - b)) = ((a ^ 2) - (b ^ 2)))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
