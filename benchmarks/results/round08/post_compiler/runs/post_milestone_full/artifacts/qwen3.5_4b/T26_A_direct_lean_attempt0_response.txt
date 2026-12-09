```lean4
theorem successor_witness_existence : ∀ x : ℤ, ∃ y : ℤ, y = x + 1 := by
  intro x
  refine' ⟨x + 1, _⟩
  rfl
```