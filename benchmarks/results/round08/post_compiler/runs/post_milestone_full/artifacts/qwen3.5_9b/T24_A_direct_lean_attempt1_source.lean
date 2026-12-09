theorem integer_midpoint_inequality (a b : ℤ) (h : a ≤ b) : 2 * a ≤ a + b := by
  have h₁ : a + a ≤ a + b := by
    -- Since a ≤ b, adding a to both sides preserves the inequality
    linarith
  -- Simplify the left side of the inequality to match the goal
  simp only [add_assoc, add_left_comm] at h₁ ⊢
  linarith