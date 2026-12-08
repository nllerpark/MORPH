import data.nat

theorem nat_monotonicity : ∀ a b : ℕ, a ≤ b → 3 * a + 2 ≤ 3 * b + 5 :=
λ a b hab, 
begin
  have h1 : 3 * a ≤ 3 * b, from hab.mul 3,
  have h2 : 2 ≤ 5, by norm_num,
  have h3 : 3 * a + 2 ≤ 3 * b + 5, from h1.add h2,
  exact h3
end