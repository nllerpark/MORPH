theorem integer_midpoint_inequality (a b : ℤ) (h : a ≤ b) : 2 * a ≤ a + b := by
  have h1 : a + a ≤ a + b := by
    -- Since a ≤ b, adding a to both sides preserves the inequality
    linarith
  -- Simplify the left side of the inequality
  simp at h1
  exact h1