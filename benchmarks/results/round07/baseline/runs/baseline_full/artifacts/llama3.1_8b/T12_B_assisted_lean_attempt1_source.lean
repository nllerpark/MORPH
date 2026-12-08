import Mathlib.Tactic.Linarith

theorem three_variable_cyclic_inequality : ∀ a b c : ℝ, ab + bc + ca ≤ a^2 + b^2 + c^2 :=
begin
  intros a b c,
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a), sq_nonneg (a - b + b - c + c - a)]
end