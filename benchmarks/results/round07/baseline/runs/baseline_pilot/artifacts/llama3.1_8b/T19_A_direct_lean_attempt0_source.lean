import math

theorem odd_vs_even_separation : ∀ n : ℤ, 2 * n + 1 ≠ 2 * n :=
by { intro n, intro h, rw [h, h] at h, exact (2 * n + 1 - 2 * n).ne }

-- or, using a more direct approach
theorem odd_vs_even_separation' : ∀ n : ℤ, 2 * n + 1 ≠ 2 * n :=
by { intro n, intro h, exact absurd (2 * n + 1 = 2 * n) (ne_of_gt (by { rw [h], exact 0 < 1 } )) }