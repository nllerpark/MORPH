```lean4
import Mathlib.Data.Rat.Basic
import Mathlib.Algebra.GroupWithOneAnnihilator.Basic

theorem right_division_cancellation (a b : ℚ) (hb : b ≠ 0) : a / b * b = a := by
  rw [div_mul_cancel₀ hb]
```