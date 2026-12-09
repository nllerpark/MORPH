import Mathlib.Data.Int

theorem int_midpoint_inequality : ∀ a b : ℤ, a ≤ b → 2 * a ≤ a + b :=
begin
  intros a b hab,
  omega,
end