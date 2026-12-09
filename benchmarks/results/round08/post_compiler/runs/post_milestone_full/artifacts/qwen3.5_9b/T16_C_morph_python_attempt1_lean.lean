-- source fingerprint: 3ee5168aa1987c5a66a72deece258187f0853152a5414f2b5db0cea97a6d3f49
-- morph statement hash: 497d6c97ba55eccd0d423eb50a8fadab785a515580ace6537b5a8aff463b94f3
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem T16_thm (a : Rat) (b : Rat) (c : Rat) (h_c_neq : (c ≠ 0)) : (((a / c) + (b / c)) = ((a + b) / c)) := by
  have h_num : (((a / c) + (b / c)) = ((a + b) / c)) := by
    field_simp <;> ring
  exact h_num

#check @T16_thm
#print axioms T16_thm

theorem T16_thm_stmt_iff : ((∀ (a : Rat), (∀ (b : Rat), (∀ (c : Rat), ((c ≠ 0) → (((a / c) + (b / c)) = ((a + b) / c))))))) ↔ ((∀ (a : Rat), (∀ (b : Rat), (∀ (c : Rat), ((c ≠ 0) → (((a / c) + (b / c)) = ((a + b) / c))))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
