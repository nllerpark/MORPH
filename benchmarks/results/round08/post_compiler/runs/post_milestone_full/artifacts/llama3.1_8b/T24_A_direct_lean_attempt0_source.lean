import data.int.gcd

theorem int_midpoint_inequality : ∀ a b : ℤ, a ≤ b → 2 * a ≤ a + b :=
λ a b hab, 
begin
  have h1 : a ≤ b, from hab,
  have h2 : a + a ≤ b + a, from add_le_add_left h1 a,
  have h3 : a + a ≤ a + b, from le_trans h2 (add_le_add_right h1 a),
  exact le_trans (mul_le_mul h3 h3 (le_refl 2)) (add_le_add_right h3 a),
end