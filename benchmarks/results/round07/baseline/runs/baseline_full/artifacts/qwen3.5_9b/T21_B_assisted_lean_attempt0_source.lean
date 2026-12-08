import Mathlib.Tactic.Omega

theorem int_add_le_add_right (a b c : ℤ) (h : a ≤ b) : a + c ≤ b + c := by
  omega