```lean4
import Mathlib.Tactic.Ring

theorem even_double_existence : ∀ n : ℕ, ∃ m : ℕ, m = 2 * n := by
  intro n
  exact ⟨2 * n, rfl⟩
```