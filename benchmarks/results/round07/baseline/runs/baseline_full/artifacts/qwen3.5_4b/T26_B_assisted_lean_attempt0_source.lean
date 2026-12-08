```lean4
import Mathlib.Data.Int.Basic

theorem successor_witness_existence (x : ℤ) : ∃ y : ℤ, y = x + 1 := by
  refine' ⟨x + 1, rfl⟩
```