import data.real.basic

theorem sum_of_squares_nonneg : ∀ a b : ℝ, 0 ≤ a^2 + b^2 :=
λ a b, by {
  have h1 : 0 ≤ a^2 := by {
    cases a with a_pos a_neg;
    { rw [a_pos] at this; exact this },
    { rw [a_neg] at this; exact this }
  },
  have h2 : 0 ≤ b^2 := by {
    cases b with b_pos b_neg;
    { rw [b_pos] at this; exact this },
    { rw [b_neg] at this; exact this }
  },
  exact le_trans (h1 + h2) (le_add_self b^2)
}