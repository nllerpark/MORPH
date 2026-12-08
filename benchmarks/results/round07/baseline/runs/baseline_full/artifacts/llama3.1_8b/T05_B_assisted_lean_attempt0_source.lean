import Mathlib.Tactic.Ring

theorem diff_of_squares_of_sums : ∀ a b : ℝ, (a + b)^2 - (a - b)^2 = 4*a*b :=
begin
  intros a b,
  ring,
end