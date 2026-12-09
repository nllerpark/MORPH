```lean4
theorem odd_ne_even : ∀ (n : ℤ), 2 * n + 1 ≠ 2 * n := by
  intro n h
  have h₁ : 2 * n + 1 = 2 * n := h
  linarith [h₁]
```