import math

theorem diff_of_squares_of_sums (a b : ℝ) : (a + b)^2 - (a - b)^2 = 4 * a * b :=
begin
  have h1 : (a + b)^2 = a^2 + 2 * a * b + b^2,
    by { rw [pow_two, pow_two] },
  have h2 : (a - b)^2 = a^2 - 2 * a * b + b^2,
    by { rw [pow_two, pow_two] },
  have h3 : (a + b)^2 - (a - b)^2 = (a^2 + 2 * a * b + b^2) - (a^2 - 2 * a * b + b^2),
    by { rw [h1, h2] },
  have h4 : (a + b)^2 - (a - b)^2 = 4 * a * b,
    by { rw [h3] },
  exact h4
end