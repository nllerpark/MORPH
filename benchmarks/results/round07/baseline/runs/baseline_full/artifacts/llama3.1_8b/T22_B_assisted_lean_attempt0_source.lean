import Mathlib.Data.Int

theorem double_neg_identity : ∀ x : ℤ, -(-x) = x :=
begin
  intro x,
  apply Int.neg_neg,
end