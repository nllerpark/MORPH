import Mathlib.Tactic.Linarith

theorem four_times_product_bound : ∀ a b : ℝ, 4 * a * b ≤ (a + b) ^ 2 :=
by
  intro a b
  calc
    4 * a * b ≤ (a - b) ^ 2 + (a - b) ^ 2
      := (sq_nonneg (a - b)).le
    _ ≤ (a + b) ^ 2
      := (add_le_add_left (sq_nonneg (a - b)).le _)