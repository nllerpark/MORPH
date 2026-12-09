import Mathlib.Tactic.FieldSimp

theorem rational_sum_over_common_denominator (a b c : ℚ) (h : c ≠ 0) :
  a / c + b / c = (a + b) / c :=
begin
  field_simp,
  refl,
end