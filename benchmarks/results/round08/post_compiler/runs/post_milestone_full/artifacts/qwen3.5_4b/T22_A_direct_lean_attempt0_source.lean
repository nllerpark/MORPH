```lean4
theorem double_negation_identity : ∀ x : ℤ, -(-x) = x := by
  intro x
  simp [Int.neg_neg]
```