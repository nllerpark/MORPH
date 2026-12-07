-- source fingerprint: 1e302f62e1082237fa68d5f353dbb6fa16d7cf7221a4e867c09a8c7d68da545f
-- morph statement hash: 2367638099a8040c7af23c16475717566238535f43f5e12aeb19cce064f0eba9
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MorphGenerated

theorem bench_ML_L_fin_sum_bound (n : Nat) (f : (Nat → ℝ)) (c : ℝ) (hb : (∀ (i : Nat), ((i < n) → ((f i) ≤ c)))) : ((Finset.sum (Finset.range n) (fun i => (f i))) ≤ (((n : ℝ)) * c)) := by
  have h1 : ((Finset.sum (Finset.range n) (fun i => (f i))) ≤ (((n : ℝ)) * c)) := by
    have hcard := Finset.sum_le_card_nsmul (Finset.range _) _ _ (by intro i hi; simp [Finset.mem_range] at hi; exact hb i hi)
    simpa [Finset.card_range, nsmul_eq_mul] using hcard
  exact h1

#check @bench_ML_L_fin_sum_bound
#print axioms bench_ML_L_fin_sum_bound

end MorphGenerated
