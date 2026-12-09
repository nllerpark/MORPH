```lean4
import Mathlib.Tactic.Linarith

theorem rational_linear_inequality (a b : ℚ) (h : a ≤ b) : 2 * a + 1 ≤ 2 * b + 1 := by
  linarith [mul_le_mul_left_of_pos_one h]
```