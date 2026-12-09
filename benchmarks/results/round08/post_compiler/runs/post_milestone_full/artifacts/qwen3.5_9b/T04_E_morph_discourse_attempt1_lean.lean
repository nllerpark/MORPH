-- source fingerprint: 08ca7ccbce6d8357589d5225265a8b09c5162d08a49b395bf0dd236d52ca6338
-- morph statement hash: 5a81a85104583cb036dea038760dc55d4245672c90e9a59c1060cc8d7e744e05
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

namespace MorphGenerated

theorem sum_of_squares_identity (a : ℝ) (b : ℝ) : ((((a + b) ^ 2) + ((a - b) ^ 2)) = ((2 * (a ^ 2)) + (2 * (b ^ 2)))) := by
  have h_therefore_1 : ((((a + b) ^ 2) + ((a - b) ^ 2)) = ((2 * (a ^ 2)) + (2 * (b ^ 2)))) := by
    ring
  exact h_therefore_1

#check @sum_of_squares_identity
#print axioms sum_of_squares_identity

theorem sum_of_squares_identity_stmt_iff : ((∀ (a : ℝ), (∀ (b : ℝ), ((((a + b) ^ 2) + ((a - b) ^ 2)) = ((2 * (a ^ 2)) + (2 * (b ^ 2))))))) ↔ ((∀ (a : ℝ), (∀ (b : ℝ), ((((a + b) ^ 2) + ((a - b) ^ 2)) = ((2 * (a ^ 2)) + (2 * (b ^ 2))))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
