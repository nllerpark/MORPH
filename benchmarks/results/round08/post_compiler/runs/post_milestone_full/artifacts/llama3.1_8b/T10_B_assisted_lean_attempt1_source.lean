import Mathlib.Tactic.Positivity

theorem sum_of_squares_nonneg : ∀ a b : ℝ, 0 ≤ a^2 + b^2 :=
  λ a b, sq_nonneg (a^2 + b^2)