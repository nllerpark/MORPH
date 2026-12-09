theorem cauchy_sum_bound (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have h1 : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  have h2 : (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2 := by ring
  have h3 : 0 ≤ a ^ 2 - 2 * a * b + b ^ 2 := by linarith
  have h4 : 2 * (a ^ 2 + b ^ 2) = 2 * a ^ 2 + 2 * b ^ 2 := by ring
  have h5 : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
  nlinarith [h3, h4, h5]