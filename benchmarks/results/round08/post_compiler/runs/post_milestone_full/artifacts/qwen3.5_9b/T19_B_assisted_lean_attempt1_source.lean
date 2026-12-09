import Mathlib.Tactic.Linarith

theorem odd_ne_even (n : ℤ) : 2 * n + 1 ≠ 2 * n := by
  intro h
  linarith