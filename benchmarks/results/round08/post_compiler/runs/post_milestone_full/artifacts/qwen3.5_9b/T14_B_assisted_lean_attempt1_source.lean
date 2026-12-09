import Mathlib.Tactic.FieldSimp

theorem right_division_cancellation (a b : ℚ) (h : b ≠ 0) : a / b * b = a := by
  field_simp [h]