```lean4
import Mathlib.Data.Int.Basic

theorem int_double_negation (x : ℤ) : -(-x) = x := by
  rw [Int.neg_neg]
```