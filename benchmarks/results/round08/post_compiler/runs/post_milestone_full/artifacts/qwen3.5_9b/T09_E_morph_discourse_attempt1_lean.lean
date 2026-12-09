-- source fingerprint: c36b72f31ecd50695cf8c055fad7f3f1641ea31be2fc176c83c527a444c71a8e
-- morph statement hash: f1a0c4c71ef62e56e8d2c3272ed022520de06a658ba8ddf17d84f492e522e233
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

namespace MorphGenerated

theorem four_times_product_bound (a : ℝ) (b : ℝ) : (((4 * a) * b) ≤ ((a + b) ^ 2)) := by
  have h_therefore_1 : (0 ≤ ((a - b) ^ 2)) := by
    positivity
  nlinarith

#check @four_times_product_bound
#print axioms four_times_product_bound

theorem four_times_product_bound_stmt_iff : ((∀ (a : ℝ), (∀ (b : ℝ), (((4 * a) * b) ≤ ((a + b) ^ 2))))) ↔ ((∀ (a : ℝ), (∀ (b : ℝ), (((4 * a) * b) ≤ ((a + b) ^ 2))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
