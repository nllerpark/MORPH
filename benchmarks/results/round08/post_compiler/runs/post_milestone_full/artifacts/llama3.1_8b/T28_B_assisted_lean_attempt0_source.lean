import data.int.gcd

theorem shifted_sum_exists : ∀ x : ℤ, ∃ y : ℤ, x + y = 5 :=
by
  intro x,
  use 5 - x,
  omega