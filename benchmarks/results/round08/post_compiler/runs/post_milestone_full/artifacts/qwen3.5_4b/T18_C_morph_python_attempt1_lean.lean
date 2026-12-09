-- source fingerprint: 10af116b1737e4fa6e258815c4f37b01a37394d3b4d0babc5d9c9f33ed5d06b0
-- morph statement hash: 693545c4ac5cd0f7b89ccb0828f550f320524ac194924a540daa3ba687a6a631
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem T18_thm (a : Rat) (b : Rat) (h : (a ≤ b)) : (((2 * a) + 1) ≤ ((2 * b) + 1)) := by
  have h1 : (((2 * a) + 1) ≤ ((2 * b) + 1)) := by
    nlinarith
  exact h1

#check @T18_thm
#print axioms T18_thm

theorem T18_thm_stmt_iff : ((∀ (a : Rat), (∀ (b : Rat), ((a ≤ b) → (((2 * a) + 1) ≤ ((2 * b) + 1)))))) ↔ ((∀ (a : Rat), (∀ (b : Rat), ((a ≤ b) → (((2 * a) + 1) ≤ ((2 * b) + 1)))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
