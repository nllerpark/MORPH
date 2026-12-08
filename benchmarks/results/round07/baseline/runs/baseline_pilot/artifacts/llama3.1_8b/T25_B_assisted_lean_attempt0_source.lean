import data.int.gcd

theorem int_additive_inverse_exists : ∀ x : ℤ, ∃ y : ℤ, x + y = 0 :=
by
  intro x
  use -x
  simp