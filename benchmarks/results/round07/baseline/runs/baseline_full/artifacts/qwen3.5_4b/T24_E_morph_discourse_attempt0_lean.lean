-- source fingerprint: df2006b8988293fc1618009871235757608bf93a7a8df21923fb3faa60356234
-- morph statement hash: 1838c9706161b868cbefb1f3d72d5b756eb0fc3b7f66bdbd5100e32be1c0e0d3
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem integer_midpoint_inequality (a : Int) (b : Int) (h1 : (a ≤ b)) : ((2 * a) ≤ (a + b)) := by
  nlinarith

#check @integer_midpoint_inequality
#print axioms integer_midpoint_inequality

theorem integer_midpoint_inequality_stmt_iff : ((∀ (a : Int), (∀ (b : Int), ((a ≤ b) → ((2 * a) ≤ (a + b)))))) ↔ ((∀ (a : Int), (∀ (b : Int), ((a ≤ b) → ((2 * a) ≤ (a + b)))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
