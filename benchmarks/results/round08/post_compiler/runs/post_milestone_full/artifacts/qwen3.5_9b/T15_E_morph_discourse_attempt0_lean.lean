-- source fingerprint: b5d1d7c9f55578cb6909da22fcd37cea22f58a2d56c97ec7d2cd703b1d3be392
-- morph statement hash: e4a67b3a51c6e9380c46e44171f72e89515fa7b2cd5f02936327529106d4d426
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem self_division_one (a : Rat) (h1 : (a ≠ 0)) : ((a / a) = 1) := by
  have h_therefore_1 : ((a / a) = 1) := by
    field_simp <;> ring
  exact h_therefore_1

#check @self_division_one
#print axioms self_division_one

theorem self_division_one_stmt_iff : ((∀ (a : Rat), ((a ≠ 0) → ((a / a) = 1)))) ↔ ((∀ (a : Rat), ((a ≠ 0) → ((a / a) = 1)))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
