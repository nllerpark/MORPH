```lean4
import Mathlib.Data.Int.Basic

theorem int_succ_strict_ineq (n : ℤ) : n < n + 1 := by
  rw [Int.lt_add_one_iff]
  norm_num
```