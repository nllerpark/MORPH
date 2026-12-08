import mathlib

theorem rational_scaling_cancellation (a b : ℚ) (hb : b ≠ 0) :
  (2 * a / b) * b = 2 * a :=
by rw [mul_assoc, mul_comm, mul_assoc, mul_one, mul_div_cancel_left]