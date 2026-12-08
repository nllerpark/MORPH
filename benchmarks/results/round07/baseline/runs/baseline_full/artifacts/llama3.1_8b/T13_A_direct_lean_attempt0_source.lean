import Mathlib.Data.Real.Basic

theorem real_linear_transitivity : ∀ a b c : ℝ, a ≤ b → b ≤ c → a ≤ c :=
  by
  intros a b c hab hbc
  apply le_trans
  exact hab
  exact hbc