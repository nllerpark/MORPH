```lean4
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

theorem sq_nonneg (x : ℝ) : 0 ≤ x ^ 2 := by
  positivity
```