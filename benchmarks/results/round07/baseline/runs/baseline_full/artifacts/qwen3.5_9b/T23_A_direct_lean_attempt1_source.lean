theorem nat_monotonicity_inequality (a b : ℕ) (h : a ≤ b) : 3 * a + 2 ≤ 3 * b + 5 := by
  have h₁ : 3 * a ≤ 3 * b := by
    exact Nat.mul_le_mul_left 3 h
  
  have h₂ : 3 * a + 2 ≤ 3 * b + 2 := by
    exact Nat.add_le_add_right h₁ 2
  
  have h₃ : 3 * b + 2 ≤ 3 * b + 5 := by
    exact Nat.add_le_add_right (by decide) (3 * b)
  
  exact le_trans h₂ h₃