```lean4
theorem odd_ne_even_separation : ∀ n : ℤ, 2 * n + 1 ≠ 2 * n := by
  intro n
  -- Assume for contradiction that 2*n + 1 = 2*n
  intro h
  -- Subtract 2*n from both sides to get 1 = 0
  have h' : (1 : ℤ) = 0 := by linarith
  -- This is a contradiction, so the assumption must be false
  exact h'
```