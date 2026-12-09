import mathlib

theorem rational_sum_over_common_denominator :
  ∀ a b c : ℚ, c ≠ 0 → (a / c) + (b / c) = (a + b) / c :=
begin
  intros a b c hc,
  rw [hc, hc],
  rw [add_div, div_add],
  refl,
end