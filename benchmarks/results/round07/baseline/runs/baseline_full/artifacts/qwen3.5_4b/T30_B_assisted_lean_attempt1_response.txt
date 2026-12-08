```lean4
theorem conjunction_commutativity {P Q : Prop} : (P ∧ Q) → (Q ∧ P) := by
  intro ⟨hp, hq⟩
  exact ⟨hq, hp⟩
```