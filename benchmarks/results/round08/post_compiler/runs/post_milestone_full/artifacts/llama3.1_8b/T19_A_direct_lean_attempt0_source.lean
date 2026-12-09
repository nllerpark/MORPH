import math

theorem odd_vs_even_separation : ∀ n : ℤ, 2 * n + 1 ≠ 2 * n :=
by { intro n, intro h, rw h at n, exact (n * 2).ne, }