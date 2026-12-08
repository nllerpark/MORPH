```lean4
theorem sum_of_squares_nonneg (a b : ℝ) : 0 ≤ a^2 + b^2 := by
  have h1 : 0 ≤ a^2 := by nlinarith [sq_nonneg a]
  have h2 : 0 ≤ b^2 := by nlinarith [sq_nonneg b]
  linarith
```