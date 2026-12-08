import Mathlib.Basic.Real.Basic

theorem sum_of_squares_nonneg (a b : ℝ) : 0 ≤ a ^ 2 + b ^ 2 := by
  have h1 : 0 ≤ a ^ 2 := sq_nonneg a
  have h2 : 0 ≤ b ^ 2 := sq_nonneg b
  exact add_nonneg h1 h2