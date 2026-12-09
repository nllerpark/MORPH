import Mathlib.Data.Real.Eq

theorem real_linear_transitivity : ∀ a b c : ℝ, a ≤ b → b ≤ c → a ≤ c :=
by linarith