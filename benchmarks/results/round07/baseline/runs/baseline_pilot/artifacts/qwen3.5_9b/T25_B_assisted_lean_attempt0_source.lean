import Mathlib.Data.Int.Basic

theorem additive_inverse_exists : ∀ (x : ℤ), ∃ (y : ℤ), x + y = 0 := by
  intro x
  refine' ⟨-x, _⟩
  simp [add_neg_self]