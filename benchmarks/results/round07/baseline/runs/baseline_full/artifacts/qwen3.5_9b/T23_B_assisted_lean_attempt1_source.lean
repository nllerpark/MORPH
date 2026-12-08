import Mathlib.Tactic.Linarith

theorem nat_monotonicity_inequality (a b : ℕ) (h : a ≤ b) : 3 * a + 2 ≤ 3 * b + 5 := by
  linarith [h]