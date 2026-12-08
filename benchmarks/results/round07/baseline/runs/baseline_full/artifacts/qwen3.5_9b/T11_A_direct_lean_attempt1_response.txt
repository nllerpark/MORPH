```lean4
import Mathlib.Data.Real.Basic

theorem cauchy_sum_bound (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have h1 : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  nlinarith [h1]
```