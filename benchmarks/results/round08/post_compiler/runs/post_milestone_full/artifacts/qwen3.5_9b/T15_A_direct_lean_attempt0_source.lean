theorem self_division_equals_one : ∀ (a : ℚ), a ≠ 0 → a / a = 1 := by
  intro a h
  rw [div_eq_mul_inv]
  simp [h, mul_inv_cancel_left]