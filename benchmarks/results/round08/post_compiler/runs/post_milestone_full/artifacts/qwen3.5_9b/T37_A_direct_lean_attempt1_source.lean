import Mathlib.Tactic

theorem pythagorean_triple_8_15_17 : 8^2 + 15^2 = 17^2 := by
  norm_num [pow_two]