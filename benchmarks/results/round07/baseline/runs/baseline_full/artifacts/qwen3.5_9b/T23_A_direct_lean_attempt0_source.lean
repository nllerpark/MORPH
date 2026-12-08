theorem nat_monotonicity_inequality (a b : ℕ) (h : a ≤ b) : 3 * a + 2 ≤ 3 * b + 5 := by
  have h₁ : 3 * a ≤ 3 * b := by
    -- Since multiplication by a positive constant preserves order
    exact Nat.mul_le_mul_left 3 h
  
  -- We need to show 3*a + 2 ≤ 3*b + 5
  -- We know 3*a ≤ 3*b, so we can add 2 to both sides: 3*a + 2 ≤ 3*b + 2
  -- Then we need to show 3*b + 2 ≤ 3*b + 5, which is true because 2 ≤ 5
  have h₂ : 3 * a + 2 ≤ 3 * b + 2 := by
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) 2
  
  have h₃ : 3 * b + 2 ≤ 3 * b + 5 := by
    -- Since 2 ≤ 5, adding the same term to both sides preserves the inequality
    exact Nat.add_le_add_right (by norm_num) (3 * b)
  
  -- By transitivity of ≤, we get the desired result
  exact le_trans h₂ h₃