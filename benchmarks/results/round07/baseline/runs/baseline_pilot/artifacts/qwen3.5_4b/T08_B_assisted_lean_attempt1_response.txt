```lean4
theorem two_variable_am_gm (a b : ℝ) : 2 * a * b ≤ a^2 + b^2 := by
  have h : (a - b)^2 ≥ 0 := by nlinarith [sq_nonneg (a - b)]
  linarith [h]
```