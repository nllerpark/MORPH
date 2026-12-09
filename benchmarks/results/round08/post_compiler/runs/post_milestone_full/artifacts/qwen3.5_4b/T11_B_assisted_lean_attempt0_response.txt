```lean4
import Mathlib.Tactic.Linarith

theorem cauchy_like_sum_bound (a b : ℝ) : (a + b)^2 ≤ 2*a^2 + 2*b^2 := by
  have h : (a - b)^2 ≥ 0 := sq_nonneg (a - b)
  linarith [h]
```