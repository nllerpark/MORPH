```lean4
theorem pythagorean_triple_8_15_17 : 
  (8 : ℕ) ^ 2 + (15 : ℕ) ^ 2 = (17 : ℕ) ^ 2 := by
  norm_num [pow_two]
```