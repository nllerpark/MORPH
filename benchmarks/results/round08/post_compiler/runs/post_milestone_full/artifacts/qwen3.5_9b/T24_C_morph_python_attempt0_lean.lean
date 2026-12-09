-- source fingerprint: c175ca79ff36182f3f967b8070b63bb59195dfdeabb20b71ae4d97e2d3cc95c1
-- morph statement hash: 1838c9706161b868cbefb1f3d72d5b756eb0fc3b7f66bdbd5100e32be1c0e0d3
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem T24_thm (a : Int) (b : Int) (h : (a ≤ b)) : ((2 * a) ≤ (a + b)) := by
  have h_1 : ((2 * a) ≤ (a + b)) := by
    omega
  exact h_1

#check @T24_thm
#print axioms T24_thm

theorem T24_thm_stmt_iff : ((∀ (a : Int), (∀ (b : Int), ((a ≤ b) → ((2 * a) ≤ (a + b)))))) ↔ ((∀ (a : Int), (∀ (b : Int), ((a ≤ b) → ((2 * a) ≤ (a + b)))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
