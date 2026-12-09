import math

theorem power_inequality : 2 ^ 10 < 1025 := by
  calc
    2 ^ 10                     = 1024
    _ < 1025                    := Nat.lt_succ_self 1024