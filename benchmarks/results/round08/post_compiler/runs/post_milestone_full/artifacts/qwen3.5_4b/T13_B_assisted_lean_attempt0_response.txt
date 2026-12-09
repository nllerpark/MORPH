```lean4
import Mathlib.Tactic.Linarith

theorem real_linear_transitivity (a b c : ℝ) (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by
  exact le_trans h₁ h₂
```