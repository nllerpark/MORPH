import Mathlib.Tactic.Linarith

theorem two_var_am_gm (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]