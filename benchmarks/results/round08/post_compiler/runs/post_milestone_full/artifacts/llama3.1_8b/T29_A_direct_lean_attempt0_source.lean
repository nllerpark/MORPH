import data.real.basic

theorem real_additive_inverse_exists : ∀ x : ℝ, ∃ y : ℝ, x + y = 0 :=
λ x, by {
  cases x with r r,
  { exact ⟨-r, by simp⟩ },
  { exact ⟨-r, by simp⟩ }
}