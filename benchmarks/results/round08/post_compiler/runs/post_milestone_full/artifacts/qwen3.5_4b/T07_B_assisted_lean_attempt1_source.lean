```lean4
theorem sq_nonneg (x : ℝ) : 0 ≤ x ^ 2 := by
  nlinarith [sq_nonneg x]
```