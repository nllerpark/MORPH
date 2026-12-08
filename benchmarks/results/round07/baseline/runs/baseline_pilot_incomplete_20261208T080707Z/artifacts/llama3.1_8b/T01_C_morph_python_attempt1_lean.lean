-- source fingerprint: fb7e4b65db684acb32641a2fa68a10cd46d9843ddfee2281ca4a0ac80a950b4d
-- morph statement hash: 4ce194f5af4038db0237095fa49aa0c78986013dbb1329d5a88a4788f7bc10b4
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

namespace MorphGenerated

theorem T01_thm (a : ℝ) (b : ℝ) : (((a + b) ^ 2) = (((a ^ 2) + ((2 * a) * b)) + (b ^ 2))) := by
  have h : (((a + b) ^ 2) = (((a ^ 2) + ((2 * a) * b)) + (b ^ 2))) := by
    ring
  exact h

#check @T01_thm
#print axioms T01_thm

theorem T01_thm_stmt_iff : ((∀ (a : ℝ), (∀ (b : ℝ), (((a + b) ^ 2) = (((a ^ 2) + ((2 * a) * b)) + (b ^ 2)))))) ↔ ((∀ (a : ℝ), (∀ (b : ℝ), (((a + b) ^ 2) = (((a ^ 2) + ((2 * a) * b)) + (b ^ 2)))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
