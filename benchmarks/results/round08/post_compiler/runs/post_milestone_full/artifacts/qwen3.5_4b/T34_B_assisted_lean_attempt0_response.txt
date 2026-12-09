```lean4
theorem conjunction_associativity_left : ∀ {P Q R : Prop}, ((P ∧ Q) ∧ R) → (P ∧ (Q ∧ R)) := by
  intro P Q R
  rintro ⟨⟨hp, hq⟩, hr⟩
  exact ⟨hp, ⟨hq, hr⟩⟩
```