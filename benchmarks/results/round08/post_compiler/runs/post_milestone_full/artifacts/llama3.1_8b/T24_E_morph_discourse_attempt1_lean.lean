-- source fingerprint: ac4104ac6c9f0310c838221fdb2226b6b9a197dcff6a7fda721f79d2619ce6ba
-- morph statement hash: 1838c9706161b868cbefb1f3d72d5b756eb0fc3b7f66bdbd5100e32be1c0e0d3
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem IntegerMidpointInequality (a : Int) (b : Int) (h1 : (a ≤ b)) : ((2 * a) ≤ (a + b)) := by
  nlinarith

#check @IntegerMidpointInequality
#print axioms IntegerMidpointInequality

theorem IntegerMidpointInequality_stmt_iff : ((∀ (a : Int), (∀ (b : Int), ((a ≤ b) → ((2 * a) ≤ (a + b)))))) ↔ ((∀ (a : Int), (∀ (b : Int), ((a ≤ b) → ((2 * a) ≤ (a + b)))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
