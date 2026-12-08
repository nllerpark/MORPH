import tactic

theorem conjunction_associativity : ∀ P Q R : Prop, ((P ∧ Q) ∧ R) → (P ∧ (Q ∧ R)) :=
by
  intro P Q R
  intro h
  split
  { exact and.left h }
  { intro h1
    split
    { exact and.left h1 }
    { exact and.right h1 } }