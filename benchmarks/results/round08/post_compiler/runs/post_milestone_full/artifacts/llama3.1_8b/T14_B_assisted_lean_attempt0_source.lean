import Mathlib.Tactic.FieldSimp

theorem div_mul_cancel₀ (a b : ℚ) (hb : b ≠ 0) : a / b * b = a :=
field_simp [div_mul_cancel₀ hb]