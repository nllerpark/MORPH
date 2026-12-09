import Mathlib.Data.Int

theorem int_monotonicity_addition : ∀ a b c : ℤ, a ≤ b → a + c ≤ b + c :=
by
  intro a b c hab
  apply le_trans
  apply le_add_self
  apply hab