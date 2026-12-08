-- source fingerprint: 132379ff4203d857ae78b7b6059329f0198766c826bfd13cf0e356313f827412
-- morph statement hash: 3b452fa0e7b6add624e23323380f416836c0c21b1e7eed807c7978d7c59da2da
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

namespace MorphGenerated

theorem NonnegativityOfSquare (x : ℝ) : (0 ≤ (x ^ 2)) := by
  have h_therefore_1 : (0 ≤ (x ^ 2)) := by
    positivity
  exact h_therefore_1

#check @NonnegativityOfSquare
#print axioms NonnegativityOfSquare

theorem NonnegativityOfSquare_stmt_iff : ((∀ (x : ℝ), (0 ≤ (x ^ 2)))) ↔ ((∀ (x : ℝ), (0 ≤ (x ^ 2)))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
