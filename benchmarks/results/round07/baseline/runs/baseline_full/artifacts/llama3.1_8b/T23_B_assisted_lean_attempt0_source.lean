import Mathlib.Data.Nat.Lemmas

theorem nat_monotonicity : ∀ a b : Nat, a ≤ b → 3 * a + 2 ≤ 3 * b + 5 :=
  by
  intro a b hab
  omega