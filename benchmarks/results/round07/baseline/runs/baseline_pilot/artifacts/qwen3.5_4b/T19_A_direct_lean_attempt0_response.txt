```lean4
theorem odd_ne_even_separation : ∀ n : ℤ, 2 * n + 1 ≠ 2 * n := by
  intro n
  -- We need to show that 2*n + 1 is not equal to 2*n.
  -- This is equivalent to showing that 1 ≠ 0 in the integers.
  have h : (2 * n + 1 : ℤ) ≠ (2 * n : ℤ) := by
    intro h_eq
    -- If they are equal, then subtracting 2*n from both sides gives 1 = 0.
    linarith [Int.add_sub_cancel_left]
  exact h
```