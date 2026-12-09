import Mathlib.Basic.Real.Basic

theorem sum_of_squares_identity (a b : ℝ) : (a + b) ^ 2 + (a - b) ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 := by
  simp only [add_sq, sub_sq]
  ring