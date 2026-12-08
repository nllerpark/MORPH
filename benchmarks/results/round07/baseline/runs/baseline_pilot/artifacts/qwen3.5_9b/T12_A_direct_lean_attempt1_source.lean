import Mathlib.Data.Real.Basic

theorem three_variable_cyclic_inequality (a b c : ℝ) : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  have h1 : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  have h2 : 0 ≤ (b - c) ^ 2 := sq_nonneg (b - c)
  have h3 : 0 ≤ (c - a) ^ 2 := sq_nonneg (c - a)
  have h4 : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 ≥ 0 := by linarith [h1, h2, h3]
  have h5 : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2 - (a * b + b * c + c * a)) := by
    ring_nf at h4 ⊢
    linarith
  have h6 : 2 * (a ^ 2 + b ^ 2 + c ^ 2 - (a * b + b * c + c * a)) ≥ 0 := by linarith [h4, h5]
  have h7 : a ^ 2 + b ^ 2 + c ^ 2 - (a * b + b * c + c * a) ≥ 0 := by linarith [h6]
  linarith [h7]