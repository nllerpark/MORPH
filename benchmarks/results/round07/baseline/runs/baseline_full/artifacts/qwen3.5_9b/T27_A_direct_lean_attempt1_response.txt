```lean4
theorem even_double_exists : ∀ n : ℕ, ∃ m : ℕ, m = 2 * n := by
  intro n
  use 2 * n
  rfl
```