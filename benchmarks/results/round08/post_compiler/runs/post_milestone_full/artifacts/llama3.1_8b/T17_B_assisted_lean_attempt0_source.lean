import Mathlib.Tactic.FieldSimp

theorem rational_scaling_cancel (a b : ℚ) (hb : b ≠ 0) :
  (2 * a / b) * b = 2 * a :=
begin
  field_simp,
  refl,
end