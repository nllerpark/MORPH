```lean4
theorem odd_ne_even_separation : ∀ n : ℤ, 2 * n + 1 ≠ 2 * n := by
  intro n
  intro h_eq
  -- If 2*n + 1 = 2*n, then subtracting 2*n from both sides gives 1 = 0.
  have h : (1 : ℤ) = 0 := by linarith [h_eq]
  exact h.elim
```