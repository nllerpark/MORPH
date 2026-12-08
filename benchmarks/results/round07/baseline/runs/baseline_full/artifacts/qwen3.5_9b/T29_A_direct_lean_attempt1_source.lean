import Mathlib.Data.Real.Basic

theorem real_additive_inverse_exists : ∀ (x : ℝ), ∃ (y : ℝ), x + y = 0 := by
  intro x
  use -x
  simp [add_comm]