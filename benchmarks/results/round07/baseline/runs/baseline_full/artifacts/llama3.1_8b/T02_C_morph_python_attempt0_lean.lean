-- source fingerprint: caf9f37d21d7fd655225fec9637cbf62f9c9c09e05f9e8631cb96486a1e2bc66
-- morph statement hash: 25b4ae7dfd8ef1a20fc95033444f6931e200ecc58e36d17f9665985e671d68d1
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

namespace MorphGenerated

theorem T02_thm (a : ℝ) (b : ℝ) : (((a - b) ^ 2) = (((a ^ 2) - ((2 * a) * b)) + (b ^ 2))) := by
  have h : (((a - b) ^ 2) = (((a ^ 2) - ((2 * a) * b)) + (b ^ 2))) := by
    ring
  exact h

#check @T02_thm
#print axioms T02_thm

theorem T02_thm_stmt_iff : ((∀ (a : ℝ), (∀ (b : ℝ), (((a - b) ^ 2) = (((a ^ 2) - ((2 * a) * b)) + (b ^ 2)))))) ↔ ((∀ (a : ℝ), (∀ (b : ℝ), (((a - b) ^ 2) = (((a ^ 2) - ((2 * a) * b)) + (b ^ 2)))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
