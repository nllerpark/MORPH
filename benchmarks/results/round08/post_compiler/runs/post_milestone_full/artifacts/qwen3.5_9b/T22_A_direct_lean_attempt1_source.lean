theorem double_negation_identity : ∀ (x : ℤ), -(-x) = x := by
  intro x
  simp [neg_add, neg_one]