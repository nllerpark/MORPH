import data.int.basic

theorem successor_witness_exists : ∀ x : ℤ, ∃ y : ℤ, y = x + 1 :=
begin
  intro x,
  use x + 1,
  refl
end