-- source fingerprint: a8848aed2f7b0d70549b6560bc0c327bea6fb744689a2ee2bdaf6d3917140e29
-- morph statement hash: 61b5c723c5b73ead3adebe02a3589b29356cd72aa3fb6c2c05c26e3fabf8fd9e
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem T14_thm (a : Rat) (b : Rat) (h : (b ≠ 0)) : (((a / b) * b) = a) := by
  have h1 : (((a / b) * b) = a) := by
    field_simp <;> ring
  exact h1

#check @T14_thm
#print axioms T14_thm

theorem T14_thm_stmt_iff : ((∀ (a : Rat), (∀ (b : Rat), ((b ≠ 0) → (((a / b) * b) = a))))) ↔ ((∀ (a : Rat), (∀ (b : Rat), ((b ≠ 0) → (((a / b) * b) = a))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
