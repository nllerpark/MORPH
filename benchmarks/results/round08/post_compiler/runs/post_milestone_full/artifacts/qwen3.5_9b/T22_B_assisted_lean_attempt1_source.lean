import Mathlib.Data.Int.Basic

theorem double_negation_identity : ∀ (x : ℤ), -(-x) = x := by
  intro x
  simp [Int.neg_neg]