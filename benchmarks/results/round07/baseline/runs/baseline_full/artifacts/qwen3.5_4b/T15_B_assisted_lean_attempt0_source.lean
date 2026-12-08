```lean4
import Mathlib.Data.Rat.Basic
import Mathlib.Tactic.FieldSimp

theorem self_division_equals_one (a : ℚ) (ha : a ≠ 0) : a / a = 1 := by
  field_simp [ha]
```