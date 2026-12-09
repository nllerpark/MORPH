import Mathlib.Tactic.Ring

theorem sum_of_squares_identity : ∀ a b : ℝ, (a + b)^2 + (a - b)^2 = 2 * a^2 + 2 * b^2 :=
begin
  intros a b,
  ring,
end