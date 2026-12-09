import Mathlib.Tactic.Omega

theorem double_negation_identity : ∀ (x : ℤ), -(-x) = x := by
  intro x
  omega