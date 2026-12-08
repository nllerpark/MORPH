```lean4
theorem integer_midpoint_inequality {a b : ℤ} (h : a ≤ b) : 2 * a ≤ a + b := by
  have h₁ : a + a ≤ a + b := by linarith [h]
  exact h₁
```