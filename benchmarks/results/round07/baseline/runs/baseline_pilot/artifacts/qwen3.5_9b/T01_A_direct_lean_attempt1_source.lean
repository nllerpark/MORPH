import Mathlib.Basic.Real.Basic

theorem square_of_sum (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  simp only [pow_two]
  ring