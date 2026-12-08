```lean4
import Mathlib.Data.Int.Order.Basic

theorem int_monotonicity_add (a b c : ℤ) (h : a ≤ b) : a + c ≤ b + c := by
  linarith [h]
```