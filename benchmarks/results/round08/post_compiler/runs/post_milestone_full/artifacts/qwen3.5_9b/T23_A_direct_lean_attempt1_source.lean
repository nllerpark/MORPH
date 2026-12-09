import Mathlib.Tactic

theorem nat_monotonicity_inequality (a b : ℕ) (h : a ≤ b) : 3 * a + 2 ≤ 3 * b + 5 := by
  have h₁ : 3 * a ≤ 3 * b := by
    exact Nat.mul_le_mul_left 3 h
  
  have h₂ : 3 * a + 2 ≤ 3 * b + 2 := by
    exact Nat.add_le_add_right h₁ 2
  
  have h₃ : 3 * b + 2 ≤ 3 * b + 5 := by
    -- Since 2 ≤ 5, adding the same term (3*b) to both sides preserves the inequality
    exact Nat.add_le_add_left (by norm_num) (3 * b)
  
  -- By transitivity of ≤, we have 3*a + 2 ≤ 3*b + 5
  exact le_trans h₂ h₃