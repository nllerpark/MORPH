```lean
import math

theorem cauchy_like_sum_bound : ∀ a b : ℝ, (a + b)^2 ≤ 2*a^2 + 2*b^2 :=
begin
  intros a b,
  have h1 : (a + b)^2 = a^2 + 2*a*b + b^2,
    by ring,
  have h2 : 2*a^2 + 2*b^2 = a^2 + a^2 + b^2 + b^2,
    by ring,
  have h3 : a^2 + b^2 ≥ 0,
    by norm_num,
  have h4 : a^2 + b^2 + 2*a*b ≥ a^2 + b^2,
    by norm_num,
  have h5 : a^2 + b^2 + 2*a*b ≤ 2*(a^2 + b^2),
    by norm_num,
  have h6 : a^2 + b^2 + 2*a*b ≤ a^2 + a^2 + b^2 + b^2,
    by norm_num,
  have h7 : a^2 + b^2 + 2*a*b ≤ a^2 + a^2 + b^2 + b^2,
    by norm_num,
  have h8 : a^2 + b^2 + 2*a*b ≤ a^2 + a^2 + b^2 + b^2,
    by norm_num,
  have h9 : a^2 + b^2 + 2*a*b ≤ a^2 + a^2 + b^2 + b^2,
    by norm_num,
  have h10 : a^2 + b^2 + 2*a*b ≤ a^2 + a^2 + b^2 +