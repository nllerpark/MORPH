-- source fingerprint: 656f8626c9d6559506260281f47a68bec6ac743ed1226d61243842fa9fbb2c24
-- morph statement hash: 61b5c723c5b73ead3adebe02a3589b29356cd72aa3fb6c2c05c26e3fabf8fd9e
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem RightDivisionCancellation (a : Rat) (b : Rat) (h1 : (b ≠ 0)) : (((a / b) * b) = a) := by
  have h_therefore_1 : (((a / b) * b) = a) := by
    field_simp <;> ring
  exact h_therefore_1

#check @RightDivisionCancellation
#print axioms RightDivisionCancellation

theorem RightDivisionCancellation_stmt_iff : ((∀ (a : Rat), (∀ (b : Rat), ((b ≠ 0) → (((a / b) * b) = a))))) ↔ ((∀ (a : Rat), (∀ (b : Rat), ((b ≠ 0) → (((a / b) * b) = a))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
