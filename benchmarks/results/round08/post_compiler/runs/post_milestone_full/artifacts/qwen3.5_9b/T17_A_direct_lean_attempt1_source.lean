```lean4
import Mathlib.Data.Rat.Defs

theorem rational_scaling_cancellation : ∀ (a b : ℚ), b ≠ 0 → (2 * a / b) * b = 2 * a := by
  intro a b h
  field_simp [h]
  <;> ring
```