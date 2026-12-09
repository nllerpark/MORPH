```lean4
import Mathlib.Basic.Real.Basic

theorem nonnegativity_of_square : ∀ x : ℝ, 0 ≤ x ^ 2 := by
  intro x
  exact sq_nonneg x
```