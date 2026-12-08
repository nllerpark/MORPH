-- source fingerprint: efd7ab19fb4d89419ce87c123f22ac40bf524ba04174496ada4512b4323f4141
-- morph statement hash: 693545c4ac5cd0f7b89ccb0828f550f320524ac194924a540daa3ba687a6a631
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem rational_linear_inequality (a : Rat) (b : Rat) (h1 : (a ≤ b)) : (((2 * a) + 1) ≤ ((2 * b) + 1)) := by
  have s1 : ((2 * a) ≤ (2 * b)) := by
    nlinarith
  have h_therefore_1 : (((2 * a) + 1) ≤ ((2 * b) + 1)) := by
    nlinarith
  exact h_therefore_1

#check @rational_linear_inequality
#print axioms rational_linear_inequality

theorem rational_linear_inequality_stmt_iff : ((∀ (a : Rat), (∀ (b : Rat), ((a ≤ b) → (((2 * a) + 1) ≤ ((2 * b) + 1)))))) ↔ ((∀ (a : Rat), (∀ (b : Rat), ((a ≤ b) → (((2 * a) + 1) ≤ ((2 * b) + 1)))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
