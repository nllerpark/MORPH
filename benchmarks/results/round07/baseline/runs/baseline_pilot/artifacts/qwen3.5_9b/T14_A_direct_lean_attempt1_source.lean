import Mathlib.Data.Rat.Basic

theorem right_division_cancellation (a b : ℚ) (h : b ≠ 0) : a / b * b = a := by
  rw [div_eq_mul_inv]
  simp [mul_assoc, mul_comm, mul_left_comm, h]