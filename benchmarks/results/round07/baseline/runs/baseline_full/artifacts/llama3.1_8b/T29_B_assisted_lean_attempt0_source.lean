import data.real.basic

theorem real_additive_inverse_exists : ∀ x : ℝ, ∃ y : ℝ, x + y = 0 :=
by
  intro x
  exists (-x)
  ring