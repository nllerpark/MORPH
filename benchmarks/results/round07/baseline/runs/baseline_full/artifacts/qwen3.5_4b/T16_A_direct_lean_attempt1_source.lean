```lean4
theorem rational_sum_common_denominator (a b c : ℚ) (hc : c ≠ 0) : 
  a / c + b / c = (a + b) / c := by
  -- Proof using the field properties of rationals, specifically distributivity of division over addition.
  have h : a / c + b / c = (a + b) / c := by
    rw [div_eq_mul_inv]
    · simp [hc]
    <;> ring
  exact h
```