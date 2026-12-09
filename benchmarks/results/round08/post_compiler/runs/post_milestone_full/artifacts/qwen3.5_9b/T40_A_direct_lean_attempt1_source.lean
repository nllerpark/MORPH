theorem concrete_strict_power_inequality : (2 : ℝ) ^ 10 < 1025 := by
  norm_num [pow_succ, mul_assoc]