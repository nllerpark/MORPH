import Mathlib.Tactic.Ring

theorem difference_of_squares : ∀ a b : ℝ, (a + b) * (a - b) = a ^ 2 - b ^ 2 :=
begin
  intros a b,
  ring,
end