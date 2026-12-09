import Mathlib.Data.Int

theorem int_midpoint_inequality : ∀ a b : ℤ, a ≤ b → 2 * a ≤ a + b :=
begin
  intros a b hab,
  have := hab,
  have := le_trans (le_mul 2 a) (le_add a b) this,
  exact this,
end