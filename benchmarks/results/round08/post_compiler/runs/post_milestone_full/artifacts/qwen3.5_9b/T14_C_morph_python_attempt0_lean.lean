-- source fingerprint: 55c49e833991961765a68999c692fa3248b1966e12c8c2e57e369a0c674d8efd
-- morph statement hash: 61b5c723c5b73ead3adebe02a3589b29356cd72aa3fb6c2c05c26e3fabf8fd9e
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem T14_thm (a : Rat) (b : Rat) (h_nonzero : (b ≠ 0)) : (((a / b) * b) = a) := by
  have h_def : (((a / b) * b) = a) := by
    field_simp <;> ring
  exact h_def

#check @T14_thm
#print axioms T14_thm

theorem T14_thm_stmt_iff : ((∀ (a : Rat), (∀ (b : Rat), ((b ≠ 0) → (((a / b) * b) = a))))) ↔ ((∀ (a : Rat), (∀ (b : Rat), ((b ≠ 0) → (((a / b) * b) = a))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
