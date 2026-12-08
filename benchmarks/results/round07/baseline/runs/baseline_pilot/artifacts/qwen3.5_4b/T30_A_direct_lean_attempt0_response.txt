```lean4
theorem conjunction_commutativity {P Q : Prop} : (P ∧ Q) → (Q ∧ P) := by
  intro h
  constructor
  · exact h.1
  · exact h.2
```