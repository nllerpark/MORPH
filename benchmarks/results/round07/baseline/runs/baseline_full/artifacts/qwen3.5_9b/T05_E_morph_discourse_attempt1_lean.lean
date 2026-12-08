-- source fingerprint: da4078a6a1cbd2a3a28fa8898f323dcfbaa2a044d07ea2765f179fd23c0b7300
-- morph statement hash: 874e0682f91c3d3300a367495fd7e58c53235a73bba26fca986834f6e9632399
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

namespace MorphGenerated

theorem difference_of_squares (a : ℝ) (b : ℝ) : ((((a + b) ^ 2) - ((a - b) ^ 2)) = ((4 * a) * b)) := by
  have h_therefore_1 : ((((a + b) ^ 2) - ((a - b) ^ 2)) = ((4 * a) * b)) := by
    ring
  exact h_therefore_1

#check @difference_of_squares
#print axioms difference_of_squares

theorem difference_of_squares_stmt_iff : ((∀ (a : ℝ), (∀ (b : ℝ), ((((a + b) ^ 2) - ((a - b) ^ 2)) = ((4 * a) * b))))) ↔ ((∀ (a : ℝ), (∀ (b : ℝ), ((((a + b) ^ 2) - ((a - b) ^ 2)) = ((4 * a) * b))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
