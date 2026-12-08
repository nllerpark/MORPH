```lean4
theorem cauchy_like_sum_bound {a b : ℝ} : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have h₁ : (a - b) ^ 2 ≥ 0 := by nlinarith
  linarith [h₁]
```