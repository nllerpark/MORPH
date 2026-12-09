```lean4
theorem right_division_cancellation (a b : ℚ) (hb : b ≠ 0) : a / b * b = a := by
  rw [div_mul_cancel hb]
```