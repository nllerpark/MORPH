import data.nat

theorem even_double_exists : ∀ n : ℕ, ∃ m : ℕ, m = 2 * n :=
begin
  intro n,
  existsi 2 * n,
  refl,
end