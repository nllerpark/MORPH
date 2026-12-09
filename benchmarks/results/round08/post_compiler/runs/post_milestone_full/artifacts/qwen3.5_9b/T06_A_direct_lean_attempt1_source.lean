import Mathlib.Basic.Real.Basic

theorem binomial_cube_expansion (a b : ℝ) : (a + b) ^ 3 = a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 := by
  simp only [pow_three]
  ring