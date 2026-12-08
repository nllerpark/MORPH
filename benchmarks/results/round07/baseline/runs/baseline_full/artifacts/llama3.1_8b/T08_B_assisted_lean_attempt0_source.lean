import Mathlib.Tactic.Linarith

theorem two_var_AM_GM : ∀ a b : ℝ, 2 * a * b ≤ a ^ 2 + b ^ 2 :=
by
  intro a b,
  nlinarith [sq_nonneg (a - b)]