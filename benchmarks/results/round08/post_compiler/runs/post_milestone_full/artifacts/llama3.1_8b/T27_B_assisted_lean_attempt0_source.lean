import data.nat

theorem even_double_exists : ∀ n : ℕ, ∃ m : ℕ, m = 2 * n :=
  by
  intro n
  exists (2 * n)
  rfl