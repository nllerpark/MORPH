import mathlib

theorem right_division_cancellation (a b : ℚ) (hb : b ≠ 0) :
  a / b * b = a :=
begin
  rw [mul_assoc, mul_one],
  exact hb
end