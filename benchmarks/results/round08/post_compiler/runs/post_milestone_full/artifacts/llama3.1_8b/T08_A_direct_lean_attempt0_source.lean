import math

theorem twoVarAMGM : ∀ a b : ℝ, 2 * a * b ≤ a ^ 2 + b ^ 2 :=
begin
  intros a b,
  have h1 : (a - b) ^ 2 ≥ 0,
  { apply pow_nonneg,
    apply sub_nonneg },
  have h2 : (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2,
  { ring },
  have h3 : a ^ 2 - 2 * a * b + b ^ 2 ≥ 0,
  { apply h1 },
  have h4 : 2 * a * b ≤ a ^ 2 + b ^ 2,
  { apply le_of_add_le_left,
    apply h3 },
  exact h4
end