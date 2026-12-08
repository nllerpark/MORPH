import Mathlib.Tactic.Omega

theorem odd_ne_even (n : ℤ) : 2 * n + 1 ≠ 2 * n := by
  intro h
  omega