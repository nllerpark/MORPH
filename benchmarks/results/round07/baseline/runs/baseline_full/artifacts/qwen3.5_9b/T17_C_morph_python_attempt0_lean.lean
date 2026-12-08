-- source fingerprint: efbcc79cd4c6ea884e3d0878dc01ab84c71b6db216242602864d1aae423357a0
-- morph statement hash: 40435f45fcb404673514b16578ec80ecb0343de7cbb88020a63189a8c1f3050d
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem T17_thm (a : Rat) (b : Rat) (h_b_neq_0 : (b ≠ 0)) : ((((2 * a) / b) * b) = (2 * a)) := by
  have h_cancel : ((((2 * a) / b) * b) = (2 * a)) := by
    field_simp <;> ring
  exact h_cancel

#check @T17_thm
#print axioms T17_thm

theorem T17_thm_stmt_iff : ((∀ (a : Rat), (∀ (b : Rat), ((b ≠ 0) → ((((2 * a) / b) * b) = (2 * a)))))) ↔ ((∀ (a : Rat), (∀ (b : Rat), ((b ≠ 0) → ((((2 * a) / b) * b) = (2 * a)))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
