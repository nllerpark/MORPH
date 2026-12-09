```lean4
theorem conjunction_associativity {P Q R : Prop} : (P ∧ Q) ∧ R → P ∧ (Q ∧ R) := by
  intro h
  cases' h with h1 h2
  constructor
  · exact h1.1
  · exact ⟨h1.2, h2⟩
```