```lean4
theorem square_of_sum (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  rw [sq, add_mul, mul_add, mul_comm]
  ring
```