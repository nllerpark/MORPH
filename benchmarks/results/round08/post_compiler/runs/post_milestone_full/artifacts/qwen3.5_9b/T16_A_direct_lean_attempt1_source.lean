import Mathlib.Data.Rat.Basic

theorem rational_sum_common_denominator (a b c : ℚ) (hc : c ≠ 0) :
    a / c + b / c = (a + b) / c := by
  simp [div_eq_mul_inv, add_mul, mul_add, mul_comm, mul_left_comm]