-- source fingerprint: 7858c3ad73eb0585564711b2eac64ef11cec63a3f859a63473a805003ede430c
-- morph statement hash: 8926654c5a9480a61ab930e80a752ebc17d4d6685f7750cfd2536a06f493e806
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem odd_ne_even (n : Int) : (((2 * n) + 1) ≠ (2 * n)) := by
  have h_therefore_1 : (((2 * n) + 1) ≠ (2 * n)) := by
    omega
  exact h_therefore_1

#check @odd_ne_even
#print axioms odd_ne_even

theorem odd_ne_even_stmt_iff : ((∀ (n : Int), (((2 * n) + 1) ≠ (2 * n)))) ↔ ((∀ (n : Int), (((2 * n) + 1) ≠ (2 * n)))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
