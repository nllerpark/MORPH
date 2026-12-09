theorem self_division_equals_one : ∀ (a : ℚ), a ≠ 0 → a / a = 1 := by
  intro a h
  field_simp [h]