import Mathlib.Tactic.Ring

theorem square_of_difference : ∀ a b : ℝ, (a - b)^2 = a^2 - 2*a*b + b^2 :=
begin
  intros a b,
  ring,
end