```lean4
import Mathlib.Tactic.Omega

theorem odd_neq_even (n : ℤ) : 2 * n + 1 ≠ 2 * n := by
  intro h
  have := congr_arg (fun x => x - 2 * n) h
  simp at this
  linarith
```