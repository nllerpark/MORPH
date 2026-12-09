```lean4
theorem self_division_equals_one (a : ℚ) (h : a ≠ 0) : a / a = 1 := by
  have h₁ : a⁻¹ * a = 1 := by field_simp [h]
  rw [← mul_one]
  simp [h₁]
```