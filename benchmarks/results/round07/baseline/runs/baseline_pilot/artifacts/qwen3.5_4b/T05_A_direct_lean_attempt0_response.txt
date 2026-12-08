```lean4
theorem diff_of_squares_of_sums (a b : ℝ) : (a + b)^2 - (a - b)^2 = 4 * a * b := by
  ring_nf
  <;> simp [mul_comm, mul_assoc]
  <;> linarith
```