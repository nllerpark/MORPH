import data.int.basic

theorem shifted_sum_exists : ∀ x : ℤ, ∃ y : ℤ, x + y = 5 :=
begin
  intro x,
  cases x with x_pos x_neg,
  { -- x is positive
    cases x_pos with x_nonneg x_pos,
    { -- x is nonnegative
      use -x,
      simp [x_nonneg],
    },
    { -- x is negative
      use -(5 - x),
      simp [x_pos],
    },
  },
  { -- x is negative
    cases x_neg with x_nonpos x_neg,
    { -- x is nonpositive
      use -x,
      simp [x_nonpos],
    },
    { -- x is positive
      use -(5 - x),
      simp [x_neg],
    },
  },
end