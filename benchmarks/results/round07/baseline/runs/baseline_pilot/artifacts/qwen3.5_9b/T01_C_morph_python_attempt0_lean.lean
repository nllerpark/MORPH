-- source fingerprint: 4f64860dfdd4b2e8961f036e08645473e5ab782264575a9b03c8dc2a3d44e976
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
  nlinarith

#check @T01_thm
#print axioms T01_thm

theorem T01_thm_stmt_iff : ((∀ (a : ℝ), (∀ (b : ℝ), (((a + b) ^ 2) = (((a ^ 2) + ((2 * a) * b)) + (b ^ 2)))))) ↔ ((∀ (a : ℝ), (∀ (b : ℝ), (((a + b) ^ 2) = (((a ^ 2) + ((2 * a) * b)) + (b ^ 2)))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
