```lean4
theorem four_times_product_bound (a b : ℝ) : 4 * a * b ≤ (a + b) ^ 2 := by
  have h₁ : (a - b) ^ 2 ≥ 0 := by nlinarith
  have h₂ : a ^ 2 - 2 * a * b + b ^ 2 ≥ 0 := by linarith [h₁]
  have h₃ : a ^ 2 + 2 * a * b + b ^ 2 ≥ 4 * a * b := by nlinarith
  linarith
```