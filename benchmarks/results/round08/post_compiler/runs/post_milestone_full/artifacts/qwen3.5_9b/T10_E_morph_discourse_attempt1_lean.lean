-- source fingerprint: 1abb09116b6cc9d19be75e943c1d133704b3246a1168771e8e61491222030575
-- morph statement hash: d82c1e19c9935dbdfc74a8d257bceb21d8398f6c759040633d8c73f90da1ba09
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

namespace MorphGenerated

theorem sum_squares_nonneg (a : ℝ) (b : ℝ) : (0 ≤ ((a ^ 2) + (b ^ 2))) := by
  have h_therefore_1 : (0 ≤ ((a ^ 2) + (b ^ 2))) := by
    nlinarith
  exact h_therefore_1

#check @sum_squares_nonneg
#print axioms sum_squares_nonneg

theorem sum_squares_nonneg_stmt_iff : ((∀ (a : ℝ), (∀ (b : ℝ), (0 ≤ ((a ^ 2) + (b ^ 2)))))) ↔ ((∀ (a : ℝ), (∀ (b : ℝ), (0 ≤ ((a ^ 2) + (b ^ 2)))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
