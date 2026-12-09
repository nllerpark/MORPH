import Mathlib.Tactic.Linarith

theorem four_times_product_bound (a b : ℝ) : 4 * a * b ≤ (a + b)^2 := by
  have h : (a - b)^2 ≥ 0 := sq_nonneg (a - b)
  ring_nf at h ⊢
  linarith [h]