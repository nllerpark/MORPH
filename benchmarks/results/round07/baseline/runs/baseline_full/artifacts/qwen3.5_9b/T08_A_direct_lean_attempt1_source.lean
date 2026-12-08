import Mathlib.Data.Real.Basic

theorem two_variable_am_gm : ∀ (a b : ℝ), 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  intro a b
  have h₁ : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  linarith