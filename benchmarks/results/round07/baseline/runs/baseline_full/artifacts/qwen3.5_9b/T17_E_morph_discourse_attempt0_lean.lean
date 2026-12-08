-- source fingerprint: 8961a320db903ffd6abc6907b1b51226ba63cd9b072857edfbac8fa064c5d298
-- morph statement hash: 40435f45fcb404673514b16578ec80ecb0343de7cbb88020a63189a8c1f3050d
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem rational_scaling_cancellation (a : Rat) (b : Rat) (h1 : (b ≠ 0)) : ((((2 * a) / b) * b) = (2 * a)) := by
  have h_therefore_1 : ((((2 * a) / b) * b) = (2 * a)) := by
    field_simp <;> ring
  exact h_therefore_1

#check @rational_scaling_cancellation
#print axioms rational_scaling_cancellation

theorem rational_scaling_cancellation_stmt_iff : ((∀ (a : Rat), (∀ (b : Rat), ((b ≠ 0) → ((((2 * a) / b) * b) = (2 * a)))))) ↔ ((∀ (a : Rat), (∀ (b : Rat), ((b ≠ 0) → ((((2 * a) / b) * b) = (2 * a)))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
