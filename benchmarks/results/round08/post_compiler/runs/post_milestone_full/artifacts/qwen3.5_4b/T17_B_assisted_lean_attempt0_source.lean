```lean4
import Mathlib.Tactic.FieldSimp

theorem rational_scaling_cancellation (a b : ℚ) (hb : b ≠ 0) : (2 * a / b) * b = 2 * a := by
  have h₁ : (2 * a / b) * b = 2 * a := by
    field_simp [hb]
  exact h₁
```