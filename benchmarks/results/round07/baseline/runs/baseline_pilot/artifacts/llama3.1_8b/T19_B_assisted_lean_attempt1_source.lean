import Mathlib.Tactic.Lean.Omega

theorem odd_vs_even_separation : ∀ n : ℤ, 2 * n + 1 ≠ 2 * n :=
begin
  intros n,
  omega,
end