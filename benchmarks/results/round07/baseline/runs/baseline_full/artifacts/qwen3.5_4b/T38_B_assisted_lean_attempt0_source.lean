```lean4
import Mathlib.Tactic.Ring

theorem pythagorean_triple_17_144_145 : (17 : ℕ) ^ 2 + (144 : ℕ) ^ 2 = (145 : ℕ) ^ 2 := by
  norm_num [Nat.pow_succ]
```