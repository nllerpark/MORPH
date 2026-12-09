import Mathlib.Data.Real.Basic

theorem four_times_product_bound (a b : ℝ) : 4 * a * b ≤ (a + b) ^ 2 := by
  have h₁ : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  have h₂ : (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2 := by ring
  have h₃ : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
  nlinarith [h₁, h₂, h₃]