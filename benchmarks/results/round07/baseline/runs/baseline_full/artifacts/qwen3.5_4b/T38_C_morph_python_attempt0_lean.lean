-- source fingerprint: 87514a35962417a2361f51b0114b58febd7ae80088ebbac8aefb8d8cac5aaea1
-- morph statement hash: 9d7f3368c6d1c5fa6c01027e7a61f5d5f5c158c14bc91364863a8079d2e0dd68
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem T38_thm : (((17 ^ 2) + (144 ^ 2)) = (145 ^ 2)) := by
  have h1 : (((17 ^ 2) + (144 ^ 2)) = (145 ^ 2)) := by
    decide
  exact h1

#check @T38_thm
#print axioms T38_thm

theorem T38_thm_stmt_iff : ((((17 ^ 2) + (144 ^ 2)) = (145 ^ 2))) ↔ ((((17 ^ 2) + (144 ^ 2)) = (145 ^ 2))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
