```lean4
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

theorem strict_power_inequality : (2 : ℝ) ^ 10 < 1025 := by
  norm_num [pow_succ]
```