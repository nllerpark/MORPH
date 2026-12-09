```lean4
theorem rational_linear_inequality {a b : ℚ} (h : a ≤ b) : 2 * a + 1 ≤ 2 * b + 1 := by
  have h₁ : 2 * a ≤ 2 * b := by
    exact mul_le_mul_left (by norm_num) h
  linarith [h₁]
```