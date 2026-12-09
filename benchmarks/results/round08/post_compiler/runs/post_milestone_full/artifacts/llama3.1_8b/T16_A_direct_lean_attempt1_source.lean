import mathlib

theorem rational_sum_over_common_denominator :
  ∀ a b c : ℚ, c ≠ 0 → (a / c) + (b / c) = (a + b) / c :=
by simp [div_add]