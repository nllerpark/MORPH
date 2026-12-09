import Mathlib.Tactic.Linarith

theorem real_le_trans (a b c : ℝ) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  exact le_trans h1 h2