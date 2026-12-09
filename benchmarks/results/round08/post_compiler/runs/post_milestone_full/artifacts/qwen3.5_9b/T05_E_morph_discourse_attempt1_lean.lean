-- source fingerprint: d30fdf37d189c8de2717c5212e504ee08470c69659edfb1448ff1a87ae47c13e
-- morph statement hash: 874e0682f91c3d3300a367495fd7e58c53235a73bba26fca986834f6e9632399
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

namespace MorphGenerated

theorem diff_sq_sums (a : ℝ) (b : ℝ) : ((((a + b) ^ 2) - ((a - b) ^ 2)) = ((4 * a) * b)) := by
  have h_therefore_1 : ((((a + b) ^ 2) - ((a - b) ^ 2)) = ((4 * a) * b)) := by
    ring
  exact h_therefore_1

#check @diff_sq_sums
#print axioms diff_sq_sums

theorem diff_sq_sums_stmt_iff : ((∀ (a : ℝ), (∀ (b : ℝ), ((((a + b) ^ 2) - ((a - b) ^ 2)) = ((4 * a) * b))))) ↔ ((∀ (a : ℝ), (∀ (b : ℝ), ((((a + b) ^ 2) - ((a - b) ^ 2)) = ((4 * a) * b))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
