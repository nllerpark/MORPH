import data.int.basic

theorem int_monotonicity_under_addition : ∀ a b c : ℤ, a ≤ b → a + c ≤ b + c :=
begin
  intros a b c hab,
  rw hab,
  exact add_le_add_left c,
end