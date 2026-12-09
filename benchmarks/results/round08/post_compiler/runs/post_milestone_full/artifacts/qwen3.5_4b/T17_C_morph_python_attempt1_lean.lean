-- source fingerprint: 8470d1b6d774b1a538d3670f3a16acec5d381dcf8c48b5839f8ee96a678d3cd9
-- morph statement hash: 40435f45fcb404673514b16578ec80ecb0343de7cbb88020a63189a8c1f3050d
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem T17_thm (a : Rat) (b : Rat) (h : (b ≠ 0)) : ((((2 * a) / b) * b) = (2 * a)) := by
  have h1 : ((((2 * a) / b) * b) = (2 * a)) := by
    field_simp <;> ring
  exact h1

#check @T17_thm
#print axioms T17_thm

theorem T17_thm_stmt_iff : ((∀ (a : Rat), (∀ (b : Rat), ((b ≠ 0) → ((((2 * a) / b) * b) = (2 * a)))))) ↔ ((∀ (a : Rat), (∀ (b : Rat), ((b ≠ 0) → ((((2 * a) / b) * b) = (2 * a)))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
