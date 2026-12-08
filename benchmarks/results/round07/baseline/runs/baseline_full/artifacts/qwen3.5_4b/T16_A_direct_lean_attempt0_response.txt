```lean4
theorem rational_sum_common_denominator (a b c : ℚ) (hc : c ≠ 0) : 
  a / c + b / c = (a + b) / c := by
  -- Proof using the field properties of rationals, specifically distributivity of division over addition.
  ring_nf
  <;> simp [div_eq_mul_inv]
  <;> field_simp [hc]
  <;> ring
```