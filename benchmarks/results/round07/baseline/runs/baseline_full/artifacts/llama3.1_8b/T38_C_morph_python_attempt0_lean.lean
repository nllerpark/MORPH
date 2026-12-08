-- source fingerprint: c8c46f36cc0c3e3fbcffc96c29b6adad7cd7055882c8b6d35d6baf825b9fbdf5
-- morph statement hash: 9d7f3368c6d1c5fa6c01027e7a61f5d5f5c158c14bc91364863a8079d2e0dd68
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem T38_thm : (((17 ^ 2) + (144 ^ 2)) = (145 ^ 2)) := by
  have h : (((17 ^ 2) + (144 ^ 2)) = (145 ^ 2)) := by
    decide
  exact h

#check @T38_thm
#print axioms T38_thm

theorem T38_thm_stmt_iff : ((((17 ^ 2) + (144 ^ 2)) = (145 ^ 2))) ↔ ((((17 ^ 2) + (144 ^ 2)) = (145 ^ 2))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
