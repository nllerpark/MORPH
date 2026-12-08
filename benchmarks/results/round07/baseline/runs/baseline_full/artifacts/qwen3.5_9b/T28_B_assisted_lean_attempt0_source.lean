import Mathlib.Tactic

theorem shifted_sum_existence : ∀ (x : ℤ), ∃ (y : ℤ), x + y = 5 := by
  intro x
  use 5 - x
  ring