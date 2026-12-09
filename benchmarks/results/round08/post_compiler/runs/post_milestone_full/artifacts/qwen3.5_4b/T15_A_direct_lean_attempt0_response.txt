```lean4
theorem self_division_equals_one (a : ℚ) (h : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv]
  field_simp [h]
```