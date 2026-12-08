```lean4
import Mathlib.Tactic.Ring

theorem diff_of_squares (a b : ℝ) : (a + b) * (a - b) = a^2 - b^2 := by
  ring
```