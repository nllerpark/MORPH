import Mathlib.Data.Int

theorem int_successor_strict_inequality : ∀ n : ℤ, n < n + 1 :=
begin
  intro n,
  omega,
end