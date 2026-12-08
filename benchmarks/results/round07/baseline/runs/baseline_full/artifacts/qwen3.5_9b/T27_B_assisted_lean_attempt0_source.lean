import Mathlib.Data.Nat.Basic

theorem even_double_exists (n : ℕ) : ∃ m : ℕ, m = 2 * n := by
  refine' ⟨2 * n, _⟩
  rfl