import data.int

theorem additive_inverse_exists : ∀ x : ℤ, ∃ y : ℤ, x + y = 0 :=
λ x, by
  cases x
  case pos n => exists y, by
    refine (n, _)
    rw [add_comm]
    exact 0
  case neg n => exists y, by
    refine (-n, _)
    rw [add_neg_self]
    exact 0