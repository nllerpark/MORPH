import Mathlib.Data.Real.Basic

theorem difference_of_squares (a b : ℝ) : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by
  ring_nf