-- source fingerprint: c057fa76f518190ee0c55d3203d7a13c01d9447e3232d881d372723db1b102be
-- morph statement hash: 8926654c5a9480a61ab930e80a752ebc17d4d6685f7750cfd2536a06f493e806
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem OddVsEvenSeparation (n : Int) : (((2 * n) + 1) ≠ (2 * n)) := by
  have h_therefore_1 : (((2 * n) + 1) ≠ (2 * n)) := by
    omega
  exact h_therefore_1

#check @OddVsEvenSeparation
#print axioms OddVsEvenSeparation

theorem OddVsEvenSeparation_stmt_iff : ((∀ (n : Int), (((2 * n) + 1) ≠ (2 * n)))) ↔ ((∀ (n : Int), (((2 * n) + 1) ≠ (2 * n)))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
