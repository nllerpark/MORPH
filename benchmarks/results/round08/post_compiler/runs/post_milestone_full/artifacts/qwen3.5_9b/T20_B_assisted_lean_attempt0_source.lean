import Mathlib.Tactic.Omega

theorem int_succ_strict_ineq (n : ℤ) : n < n + 1 := by
  omega