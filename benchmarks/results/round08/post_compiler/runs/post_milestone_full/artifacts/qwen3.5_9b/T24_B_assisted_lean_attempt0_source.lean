import Mathlib.Tactic.Omega

theorem int_midpoint_inequality (a b : ℤ) (h : a ≤ b) : 2 * a ≤ a + b := by
  omega