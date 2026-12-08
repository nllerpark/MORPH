theorem even_double_exists : ∀ n : ℕ, ∃ m : ℕ, m = 2 * n := by
  intro n
  refine' ⟨2 * n, rfl⟩