import Mathlib.Data.Int.Basic

theorem successor_witness_exists : ∀ (x : ℤ), ∃ (y : ℤ), y = x + 1 := by
  intro x
  refine' ⟨x + 1, _⟩
  rfl