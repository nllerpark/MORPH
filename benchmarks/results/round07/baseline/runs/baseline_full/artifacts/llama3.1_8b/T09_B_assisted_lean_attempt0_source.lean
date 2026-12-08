import Mathlib.Tactic.Linarith

theorem four_times_product_bound : ∀ a b : ℝ, 4 * a * b ≤ (a + b) ^ 2 :=
by
  intro a b
  nlinarith [sq_nonneg (a - b)]