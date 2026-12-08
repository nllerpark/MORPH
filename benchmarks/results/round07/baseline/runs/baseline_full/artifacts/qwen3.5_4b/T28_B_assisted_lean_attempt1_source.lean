```lean4
theorem shifted_sum_existence (x : ℤ) : ∃ y : ℤ, x + y = 5 := by
  use 5 - x
  simp [sub_eq_iff_add_eq]
  <;> ring
```