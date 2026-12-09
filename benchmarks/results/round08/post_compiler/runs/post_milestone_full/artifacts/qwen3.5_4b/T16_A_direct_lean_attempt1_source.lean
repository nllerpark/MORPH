```lean4
theorem rational_sum_common_denominator (a b : ℚ) (c : ℚ) (hc : c ≠ 0) : 
  a / c + b / c = (a + b) / c := by
  rw [div_add_div_same]
```