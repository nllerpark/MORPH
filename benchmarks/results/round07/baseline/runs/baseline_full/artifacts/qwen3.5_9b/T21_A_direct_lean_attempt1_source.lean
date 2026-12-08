theorem int_add_le_add_right (a b c : ℤ) (h : a ≤ b) : a + c ≤ b + c := by
  -- The order on integers is defined such that addition preserves the order.
  -- We can prove this by unfolding the definition of `≤` on integers, which relies on the sign of the difference.
  -- Let's use the property that if a ≤ b, then b - a ≥ 0.
  -- Then (b + c) - (a + c) = b - a ≥ 0, so a + c ≤ b + c.
  have h_diff : b - a ≥ 0 := by
    -- By definition of ≤ on integers: a ≤ b ↔ b - a ≥ 0
    exact Int.le_iff_sub_le.mp h
  -- Now we show (b + c) - (a + c) = b - a
  have h_eq : (b + c) - (a + c) = b - a := by
    ring
  -- Since b - a ≥ 0, then (b + c) - (a + c) ≥ 0
  have h_diff2 : (b + c) - (a + c) ≥ 0 := by
    rw [h_eq]
    exact h_diff
  -- Therefore a + c ≤ b + c
  exact Int.le_iff_sub_le.mpr h_diff2