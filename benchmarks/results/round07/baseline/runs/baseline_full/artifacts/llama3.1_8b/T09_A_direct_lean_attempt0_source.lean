import math

theorem four_times_product_bound : ∀ a b : ℝ, 4 * a * b ≤ (a + b)^2 :=
λ a b, by
  have h1 : 0 ≤ (a + b)^2, from (a + b)^2 ≥ 0
  have h2 : 0 ≤ a * b, from a * b ≥ 0
  have h3 : 0 ≤ a + b, from a + b ≥ 0
  have h4 : 0 ≤ a, from a ≥ 0
  have h5 : 0 ≤ b, from b ≥ 0
  have h6 : a + b ≤ (a + b)^2, from (a + b)^2 ≥ a + b
  have h7 : a + b ≤ 2 * a + 2 * b, from a + b ≤ 2 * a + 2 * b
  have h8 : 2 * a + 2 * b ≤ 4 * a + 4 * b, from 2 * a + 2 * b ≤ 4 * a + 4 * b
  have h9 : 4 * a + 4 * b ≤ (a + b)^2, from (a + b)^2 ≥ 4 * a + 4 * b
  have h10 : 4 * a * b ≤ (a + b)^2, from h1.trans (h2.trans h9)
  exact h10