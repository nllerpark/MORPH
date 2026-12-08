import Lean

theorem conjunction_associativity : ∀ P Q R : Prop, ((P ∧ Q) ∧ R) → (P ∧ (Q ∧ R)) :=
by
  intro P Q R
  intro h
  exact and.intro (and.intro (and.left h) (and.right h)) (and.right h)