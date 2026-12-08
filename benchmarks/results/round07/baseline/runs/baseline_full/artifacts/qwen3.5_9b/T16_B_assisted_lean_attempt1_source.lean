import Mathlib.Tactic.FieldSimp

theorem rational_sum_common_denominator (a b c : ℚ) (hc : c ≠ 0) :
    a / c + b / c = (a + b) / c := by
  rw [add_comm]
  field_simp [hc]