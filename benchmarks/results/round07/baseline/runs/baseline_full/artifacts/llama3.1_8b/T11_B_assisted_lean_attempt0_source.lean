import Mathlib.Tactic.Linarith

theorem cauchy_sum_bound : ∀ a b : ℝ, (a + b)^2 ≤ 2 * a^2 + 2 * b^2 :=
begin
  intros a b,
  nlinarith [sq_nonneg (a - b)],
end