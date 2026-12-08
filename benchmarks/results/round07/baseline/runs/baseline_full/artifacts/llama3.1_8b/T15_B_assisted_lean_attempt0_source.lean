import Mathlib.Tactic.FieldSimp

theorem self_division_equals_one : ∀ a : ℚ, a ≠ 0 → a / a = 1 :=
begin
  intro a,
  intro ha,
  field_simp at ha,
end