```lean4
theorem natural_number_monotonicity : ∀ (a b : ℕ), a ≤ b → 3 * a + 2 ≤ 3 * b + 5 := by
  intro a b h
  have h₁ : 3 * a ≤ 3 * b := Nat.mul_le_mul_left 3 h
  have h₂ : 3 * a + 2 ≤ 3 * b + 2 := Nat.add_le_add_left h₁ 2
  have h₃ : 3 * b + 2 ≤ 3 * b + 5 := by
    norm_num [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  exact Nat.le_trans h₂ h₃
```