```lean4
theorem strict_power_inequality : (2 : ℕ) ^ 10 < 1025 := by
  norm_num [pow_succ]
```