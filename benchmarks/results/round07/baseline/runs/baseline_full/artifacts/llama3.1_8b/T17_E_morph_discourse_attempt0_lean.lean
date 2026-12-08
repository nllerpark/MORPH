-- source fingerprint: 9200b0e53321aa03834d528ceb60077e61271112a9be9a74de98ffa7b22d0b4d
-- morph statement hash: 40435f45fcb404673514b16578ec80ecb0343de7cbb88020a63189a8c1f3050d
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem RationalScalingCancellation (a : Rat) (b : Rat) (h1 : (b ≠ 0)) : ((((2 * a) / b) * b) = (2 * a)) := by
  have h_therefore_1 : ((((2 * a) / b) * b) = (2 * a)) := by
    field_simp <;> ring
  exact h_therefore_1

#check @RationalScalingCancellation
#print axioms RationalScalingCancellation

theorem RationalScalingCancellation_stmt_iff : ((∀ (a : Rat), (∀ (b : Rat), ((b ≠ 0) → ((((2 * a) / b) * b) = (2 * a)))))) ↔ ((∀ (a : Rat), (∀ (b : Rat), ((b ≠ 0) → ((((2 * a) / b) * b) = (2 * a)))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
