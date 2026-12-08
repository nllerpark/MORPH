import Mathlib.Tactic.FieldSimp

theorem div_mul_cancel₀ (a b : ℚ) (hb : b ≠ 0) : a / b * b = a :=
by field_simp [hb]