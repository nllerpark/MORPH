import Mathlib.Tactic.FieldSimp

theorem self_division_equals_one (a : ℚ) (h : a ≠ 0) : a / a = 1 := by
  field_simp [h]