```lean4
import Mathlib.Data.Nat.Basic

theorem nat_monotonicity_3a_plus_2_le_3b_plus_5 (a b : ℕ) (h : a ≤ b) : 3 * a + 2 ≤ 3 * b + 5 := by
  omega
```