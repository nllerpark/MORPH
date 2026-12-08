```lean4
theorem integer_successor_strict_inequality : ∀ n : ℤ, n < n + 1 := by
  intro n
  -- Use the `linarith` tactic to solve linear arithmetic problems automatically.
  linarith [Int.lt_add_one_self]
```