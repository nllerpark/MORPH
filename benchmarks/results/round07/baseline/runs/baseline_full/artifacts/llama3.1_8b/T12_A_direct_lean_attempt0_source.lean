import math

open real

theorem three_variable_cyclic_inequality : ∀ a b c : ℝ, a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 :=
begin
  intros a b c,
  have h1 : (a - b) ^ 2 ≥ 0, by norm_num,
  have h2 : (b - c) ^ 2 ≥ 0, by norm_num,
  have h3 : (c - a) ^ 2 ≥ 0, by norm_num,
  have h4 : a ^ 2 + b ^ 2 ≥ 2 * a * b, by norm_num,
  have h5 : b ^ 2 + c ^ 2 ≥ 2 * b * c, by norm_num,
  have h6 : c ^ 2 + a ^ 2 ≥ 2 * c * a, by norm_num,
  have h7 : a ^ 2 + b ^ 2 + c ^ 2 ≥ a * b + b * c + c * a, by linarith,
  exact h7,
end