import Mathlib.Tactic.FieldSimp

theorem right_division_cancellation (a b : ℚ) (hb : b ≠ 0) : a / b * b = a := by
  field_simp [hb]
  <;> ring