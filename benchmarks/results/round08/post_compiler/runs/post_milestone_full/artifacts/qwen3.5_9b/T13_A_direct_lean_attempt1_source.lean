import Mathlib.Data.Real.Basic

theorem real_linear_transitivity : ∀ (a b c : ℝ), a ≤ b → b ≤ c → a ≤ c := by
  intro a b c h₁ h₂
  exact le_trans h₁ h₂