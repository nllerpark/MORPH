```lean4
theorem cyclic_inequality (a b c : ℝ) : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  have h1 : (a - b) ^ 2 ≥ 0 := by nlinarith [sq_nonneg (a - b)]
  have h2 : (b - c) ^ 2 ≥ 0 := by nlinarith [sq_nonneg (b - c)]
  have h3 : (c - a) ^ 2 ≥ 0 := by nlinarith [sq_nonneg (c - a)]
  linarith [h1, h2, h3]
```