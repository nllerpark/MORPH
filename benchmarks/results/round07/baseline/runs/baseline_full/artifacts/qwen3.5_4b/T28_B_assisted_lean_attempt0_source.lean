```lean4
import Mathlib.Tactic.Ring

theorem shifted_sum_existence (x : ℤ) : ∃ y : ℤ, x + y = 5 := by
  use 5 - x
  rw [sub_eq_iff_add_eq]
  <;> omega
```