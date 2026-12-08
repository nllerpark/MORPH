theorem conjunction_associativity_impl : ∀ (P Q R : Prop), (P ∧ Q) ∧ R → P ∧ (Q ∧ R) := by
  intro P Q R h
  exact ⟨h.1.1, ⟨h.1.2, h.2⟩⟩