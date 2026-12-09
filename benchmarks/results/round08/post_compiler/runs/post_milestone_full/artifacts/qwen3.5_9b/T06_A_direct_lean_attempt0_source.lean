import Mathlib.Data.Real.Basic

theorem binomial_cube_expansion (a b : ℝ) : (a + b) ^ 3 = a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 := by
  simp only [pow_three, mul_add, add_mul, mul_assoc, mul_comm, mul_left_comm]
  ring