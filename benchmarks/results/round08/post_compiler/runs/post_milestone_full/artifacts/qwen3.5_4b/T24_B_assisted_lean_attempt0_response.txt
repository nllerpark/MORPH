```lean4
import Mathlib.Data.Int.Basic

theorem integer_midpoint_inequality (a b : ℤ) (h : a ≤ b) : 2 * a ≤ a + b := by
  linarith [h]
```