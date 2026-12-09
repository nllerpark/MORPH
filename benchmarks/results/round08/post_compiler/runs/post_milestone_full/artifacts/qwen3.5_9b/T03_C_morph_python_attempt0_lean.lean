-- source fingerprint: 65258c3d77042d423ba64b89d1c42a2d622b3361b53134c3f500506612306701
-- morph statement hash: 2388243cd15990248dba73b9cccbc5bc20cc7ee564b03cdf6096839c94e8d407
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

namespace MorphGenerated

theorem T03_thm (a : ℝ) (b : ℝ) : (((a + b) * (a - b)) = ((a ^ 2) - (b ^ 2))) := by
  nlinarith

#check @T03_thm
#print axioms T03_thm

theorem T03_thm_stmt_iff : ((∀ (a : ℝ), (∀ (b : ℝ), (((a + b) * (a - b)) = ((a ^ 2) - (b ^ 2)))))) ↔ ((∀ (a : ℝ), (∀ (b : ℝ), (((a + b) * (a - b)) = ((a ^ 2) - (b ^ 2)))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
