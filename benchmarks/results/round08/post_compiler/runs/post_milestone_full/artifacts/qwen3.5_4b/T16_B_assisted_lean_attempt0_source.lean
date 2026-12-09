```lean4
import Mathlib.Data.Rat.Basic
import Mathlib.Tactic.FieldSimp

theorem rational_sum_over_common_denominator (a b c : ℚ) (hc : c ≠ 0) : 
    a / c + b / c = (a + b) / c := by
  rw [add_div]
```