import Mathlib.Data.Real

theorem nonnegativity_of_square : ∀ x : ℝ, 0 ≤ x^2 :=
begin
  intro x,
  cases x with pos neg,
  { rw [pos, pos.sq],
    exact pos.le },
  { rw [neg, neg.sq],
    exact neg.le },
end