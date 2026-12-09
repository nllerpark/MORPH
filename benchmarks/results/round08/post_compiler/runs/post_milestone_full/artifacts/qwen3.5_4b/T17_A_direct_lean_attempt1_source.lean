```lean4
theorem rational_scaling_cancellation {a b : ℚ} (hb : b ≠ 0) : (2 * a / b) * b = 2 * a := by
  have h₁ : (2 * a / b) * b = 2 * a := by
    calc
      (2 * a / b) * b = (2 * a) / b * b := by ring
      _ = 2 * a := by
        field_simp [hb]
        <;> ring
  exact h₁
```