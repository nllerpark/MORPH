-- source fingerprint: b78d13833241cd5db60e9c607bad3e46334ae9463bed094c4af4355e6348976b
-- morph statement hash: 693545c4ac5cd0f7b89ccb0828f550f320524ac194924a540daa3ba687a6a631
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem rational_linear_inequality_preservation (a : Rat) (b : Rat) (h1 : (a ≤ b)) : (((2 * a) + 1) ≤ ((2 * b) + 1)) := by
  nlinarith

#check @rational_linear_inequality_preservation
#print axioms rational_linear_inequality_preservation

theorem rational_linear_inequality_preservation_stmt_iff : ((∀ (a : Rat), (∀ (b : Rat), ((a ≤ b) → (((2 * a) + 1) ≤ ((2 * b) + 1)))))) ↔ ((∀ (a : Rat), (∀ (b : Rat), ((a ≤ b) → (((2 * a) + 1) ≤ ((2 * b) + 1)))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
