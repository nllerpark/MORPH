import Mathlib.Data.Rat

theorem rational_linear_inequality : ∀ a b : ℚ, a ≤ b → 2 * a + 1 ≤ 2 * b + 1 :=
begin
  intros a b hab,
  exact hab,
end