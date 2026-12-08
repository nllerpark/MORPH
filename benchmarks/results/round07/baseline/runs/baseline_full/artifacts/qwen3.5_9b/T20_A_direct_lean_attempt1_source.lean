```lean4
import Mathlib.Data.Int.Order.Basic

theorem int_succ_lt_self_add_one (n : ℤ) : n < n + 1 := by
  exact Int.lt_add_one n
```