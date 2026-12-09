import data.int

theorem doubleNegationIdentity : ∀ x : ℤ, -(-x) = x :=
by
  intro x
  cases x
  . intro pos
    rw [Int.negate_neg, pos]
  . intro neg
    rw [Int.negate_neg, neg]