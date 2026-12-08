```lean4
theorem integer_monotonicity_addition (a b c : ℤ) (h : a ≤ b) : a + c ≤ b + c := by
  linarith [h]
```