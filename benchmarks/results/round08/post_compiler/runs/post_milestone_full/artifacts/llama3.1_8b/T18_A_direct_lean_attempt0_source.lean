import data.real.basic

variables (a b : ℚ)

theorem rational_linear_inequality : a ≤ b → 2 * a + 1 ≤ 2 * b + 1 :=
by {
  intros h,
  rw [h, h],
  exact add_le_add_left (add_one_le_add_one h)
}