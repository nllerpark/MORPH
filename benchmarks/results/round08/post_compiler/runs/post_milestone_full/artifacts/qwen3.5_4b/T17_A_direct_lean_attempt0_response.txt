```lean4
theorem rational_scaling_cancellation {a b : ℚ} (hb : b ≠ 0) : (2 * a / b) * b = 2 * a := by
  have h₁ : 2 * a / b * b = 2 * a := by
    rw [mul_comm]
    -- Simplify the expression using field properties of ℚ
    ring_nf
    <;> field_simp [hb]
    <;> norm_num
  exact h₁
```