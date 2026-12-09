import Mathlib.Data.Int.Order.Basic

theorem int_add_le_add_right (a b c : ℤ) (h : a ≤ b) : a + c ≤ b + c := by
  exact Int.add_le_add_right h