```lean4
theorem cyclic_inequality (a b c : ℝ) : 
  a * b + b * c + c * a ≤ a^2 + b^2 + c^2 := by
  have h1 : 0 ≤ (a - b)^2 + (b - c)^2 + (c - a)^2 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
```