import Mathlib.Data.Real.Basic

theorem nonnegativity_of_square : ∀ x : ℝ, 0 ≤ x ^ 2 := by
  intro x
  nlinarith [sq_nonneg x]