```lean4
import Mathlib.Data.Nat.Basic

theorem cube_sum_identity : (3 : ℕ)^3 + (4 : ℕ)^3 + (5 : ℕ)^3 = (6 : ℕ)^3 := by
  norm_num
```