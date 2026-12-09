```lean4
theorem additive_inverse_existence : ∀ x : ℤ, ∃ y : ℤ, x + y = 0 := by
  intro x
  use -x
  simp [add_neg_eq_zero]
```