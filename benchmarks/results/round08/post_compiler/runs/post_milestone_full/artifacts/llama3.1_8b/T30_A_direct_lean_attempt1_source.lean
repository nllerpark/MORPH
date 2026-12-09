import Lean

theorem conjunctionCommutativity (P Q : Prop) : P ∧ Q → Q ∧ P := by
  intro h
  cases h with p q
  exact ⟨q, p⟩