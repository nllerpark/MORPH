```lean4
import Mathlib.Tactic.Linarith

theorem cyclic_inequality (a b c : ℝ) : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  have h1 : (a - b) ^ 2 ≥ 0 := sq_nonneg _
  have h2 : (b - c) ^ 2 ≥ 0 := sq_nonneg _
  have h3 : (c - a) ^ 2 ≥ 0 := sq_nonneg _
  linarith [h1, h2, h3]
```