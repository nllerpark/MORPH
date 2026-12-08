```lean4
theorem additive_inverse_existence : ∀ x : ℤ, ∃ y : ℤ, x + y = 0 := by
  intro x
  refine' ⟨-x, _⟩
  simp [add_neg_eq_zero]
```