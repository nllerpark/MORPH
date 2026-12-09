-- source fingerprint: 291ffa18d67f64b00f6aa31bc89c50083b2b82c2ee5d0571e6d874dca414eb39
-- morph statement hash: eb6acf12040572afeb955351e95bda28ef85a5d4279c214e7327c66f0c0d6ee5
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

namespace MorphGenerated

theorem T08_thm (a : ℝ) (b : ℝ) : (((2 * a) * b) ≤ ((a ^ 2) + (b ^ 2))) := by
  have h1 : (0 ≤ ((a - b) ^ 2)) := by
    positivity
  have h2 : (((a - b) ^ 2) = (((a ^ 2) - ((2 * a) * b)) + (b ^ 2))) := by
    ring
  have h3 : (0 ≤ (((a ^ 2) - ((2 * a) * b)) + (b ^ 2))) := by
    nlinarith
  have h4 : (((2 * a) * b) ≤ ((a ^ 2) + (b ^ 2))) := by
    nlinarith
  exact h4

#check @T08_thm
#print axioms T08_thm

theorem T08_thm_stmt_iff : ((∀ (a : ℝ), (∀ (b : ℝ), (((2 * a) * b) ≤ ((a ^ 2) + (b ^ 2)))))) ↔ ((∀ (a : ℝ), (∀ (b : ℝ), (((2 * a) * b) ≤ ((a ^ 2) + (b ^ 2)))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
