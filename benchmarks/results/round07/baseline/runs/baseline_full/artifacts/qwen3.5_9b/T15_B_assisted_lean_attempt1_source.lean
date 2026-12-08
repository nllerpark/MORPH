import Mathlib.Tactic.FieldSimp

theorem self_division_eq_one (a : ℚ) (h : a ≠ 0) : a / a = 1 := by
  apply div_self h