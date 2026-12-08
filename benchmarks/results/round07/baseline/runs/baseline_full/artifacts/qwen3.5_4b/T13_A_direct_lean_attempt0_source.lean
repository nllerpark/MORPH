```lean4
theorem real_linear_transitivity {a b c : ℝ} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by
  linarith [h₁, h₂]
```