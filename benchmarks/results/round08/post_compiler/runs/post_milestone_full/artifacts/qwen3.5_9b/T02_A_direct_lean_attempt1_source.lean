import Mathlib.Basic.Real.Basic

theorem square_of_difference (a b : ℝ) : (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2 := by
  simp only [sub_eq_add_neg, add_assoc, mul_comm, mul_left_comm, mul_assoc]
  ring