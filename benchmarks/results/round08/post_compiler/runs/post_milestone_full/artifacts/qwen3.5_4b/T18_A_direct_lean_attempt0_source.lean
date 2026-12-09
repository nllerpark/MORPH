```lean4
theorem rational_linear_inequality {a b : ℚ} (h : a ≤ b) : 2 * a + 1 ≤ 2 * b + 1 := by
  rw [mul_add, mul_one] at h ⊢
  -- Use the property that if a ≤ b, then c * a ≤ c * b for any non-negative c.
  linarith
```