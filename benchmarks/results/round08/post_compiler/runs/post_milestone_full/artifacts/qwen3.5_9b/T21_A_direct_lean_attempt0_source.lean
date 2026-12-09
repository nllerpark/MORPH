theorem int_add_le_add_right (a b c : ℤ) (h : a ≤ b) : a + c ≤ b + c := by
  -- Use the built-in lemma `add_le_add_right` which states exactly this property for integers.
  exact add_le_add_right h c