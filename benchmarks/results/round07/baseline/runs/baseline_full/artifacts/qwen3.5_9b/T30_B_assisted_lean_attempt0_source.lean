import Init.Core

theorem conjunction_comm : ∀ (P Q : Prop), (P ∧ Q) → (Q ∧ P) := by
  intro P Q h
  exact ⟨h.2, h.1⟩