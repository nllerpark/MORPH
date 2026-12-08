-- source fingerprint: 12a4a36ed3857ce1a9eeb1d2e8fcf93a6b0717ad737ac01aa9190dc21c679a8f
-- morph statement hash: e7fedcb91ce43aadd8e7d1431a21fe436d4636fdd8407a0b07ae1febb311d8e4
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem double_negation_identity (x : Int) : ((-(-x)) = x) := by
  have h_therefore_1 : ((-(-x)) = x) := by
    ring
  exact h_therefore_1

#check @double_negation_identity
#print axioms double_negation_identity

theorem double_negation_identity_stmt_iff : ((∀ (x : Int), ((-((-(x)))) = x))) ↔ ((∀ (x : Int), ((-(-x)) = x))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
