import Mathlib.Tactic.Linarith

theorem nat_monotonicity_3a_plus_2_le_3b_plus_5 (a b : ℕ) (h : a ≤ b) : 3 * a + 2 ≤ 3 * b + 5 := by
  have h₁ : a ≤ b := h
  have h₂ : 3 * a ≤ 3 * b := by
    exact Nat.mul_le_mul_left 3 h₁
  omega