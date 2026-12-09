-- source fingerprint: 87c4aef217dcebfbf00f1af87bfbcd9b2fba1734f19e9cb12cfa9ddc5dcbe940
-- morph statement hash: e4a67b3a51c6e9380c46e44171f72e89515fa7b2cd5f02936327529106d4d426
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem SelfDivisionEqualsOne (a : Rat) (h1 : (a ≠ 0)) : ((a / a) = 1) := by
  have h_therefore_1 : ((a / a) = 1) := by
    field_simp <;> ring
  exact h_therefore_1

#check @SelfDivisionEqualsOne
#print axioms SelfDivisionEqualsOne

theorem SelfDivisionEqualsOne_stmt_iff : ((∀ (a : Rat), ((a ≠ 0) → ((a / a) = 1)))) ↔ ((∀ (a : Rat), ((a ≠ 0) → ((a / a) = 1)))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
