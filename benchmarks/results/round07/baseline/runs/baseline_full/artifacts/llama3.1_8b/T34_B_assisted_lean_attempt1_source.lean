import Mathlib.Tactic.Tauto

theorem conjunction_associativity : ∀ (P Q R : Prop), ((P ∧ Q) ∧ R) → (P ∧ (Q ∧ R)) :=
  λ P Q R h, tauto