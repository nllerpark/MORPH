import Mathlib.Data.Int.Basic

theorem additive_inverse_exists : ∀ (x : ℤ), ∃ (y : ℤ), x + y = 0 := by
  intro x
  use -x
  simp [add_comm]