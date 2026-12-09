theorem conjunction_associativity_impl (P Q R : Prop) : ((P ∧ Q) ∧ R) → (P ∧ (Q ∧ R)) := by
  intro h
  cases' h with h1 h2
  cases' h1 with hP hQ
  exact And.intro hP (And.intro hQ h2)