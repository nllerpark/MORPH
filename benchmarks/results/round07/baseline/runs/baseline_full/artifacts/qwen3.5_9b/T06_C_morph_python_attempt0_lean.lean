-- source fingerprint: ac3e791803e43b9f7f65090c5829050e6a8b294a0699c3be5fc5f968e5d13fb6
-- morph statement hash: ff406747f00504a3069dbaecfeed5fea29f0d9961e992d209b352e8d1eb15fd6
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

namespace MorphGenerated

theorem T06_thm (a : ℝ) (b : ℝ) : (((a + b) ^ 3) = ((((a ^ 3) + ((3 * (a ^ 2)) * b)) + ((3 * a) * (b ^ 2))) + (b ^ 3))) := by
  nlinarith

#check @T06_thm
#print axioms T06_thm

theorem T06_thm_stmt_iff : ((∀ (a : ℝ), (∀ (b : ℝ), (((a + b) ^ 3) = ((((a ^ 3) + ((3 * (a ^ 2)) * b)) + ((3 * a) * (b ^ 2))) + (b ^ 3)))))) ↔ ((∀ (a : ℝ), (∀ (b : ℝ), (((a + b) ^ 3) = ((((a ^ 3) + ((3 * (a ^ 2)) * b)) + ((3 * a) * (b ^ 2))) + (b ^ 3)))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
