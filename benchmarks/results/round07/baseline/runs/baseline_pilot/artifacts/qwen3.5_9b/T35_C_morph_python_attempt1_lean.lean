-- source fingerprint: 78930546c270b76f7c45d67cb42d93bc362ecdbb00d64bbf071b386bcda4e245
-- morph statement hash: d7e1556e3b36fedde11a5f14a84b8aafcc946a60796121ec77b493c8d0cb578e
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem T35_thm : (((3 ^ 2) + (4 ^ 2)) = (5 ^ 2)) := by
  nlinarith

#check @T35_thm
#print axioms T35_thm

theorem T35_thm_stmt_iff : ((((3 ^ 2) + (4 ^ 2)) = (5 ^ 2))) ↔ ((((3 ^ 2) + (4 ^ 2)) = (5 ^ 2))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
