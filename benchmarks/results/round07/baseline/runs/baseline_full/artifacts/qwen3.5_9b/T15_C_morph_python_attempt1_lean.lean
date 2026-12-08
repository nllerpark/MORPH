-- source fingerprint: aefef99d59ea3f0c477607f1fb31c483c4b246a6a00b151c5d96d2392ea4baa5
-- morph statement hash: e4a67b3a51c6e9380c46e44171f72e89515fa7b2cd5f02936327529106d4d426
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem T15_thm (a : Rat) (h_nonzero : (a ≠ 0)) : ((a / a) = 1) := by
  have h_one : ((a / a) = 1) := by
    field_simp <;> ring
  exact h_one

#check @T15_thm
#print axioms T15_thm

theorem T15_thm_stmt_iff : ((∀ (a : Rat), ((a ≠ 0) → ((a / a) = 1)))) ↔ ((∀ (a : Rat), ((a ≠ 0) → ((a / a) = 1)))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
