import Mathlib.Basic.Real.Basic

theorem difference_of_squares_of_sums (a b : ℝ) : (a + b) ^ 2 - (a - b) ^ 2 = 4 * a * b := by
  simp only [pow_two, mul_add, mul_sub, add_mul, sub_mul]
  ring