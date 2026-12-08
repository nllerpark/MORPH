theorem conjunction_comm (P Q : Prop) : (P ∧ Q) → (Q ∧ P) := by
  intro h
  exact ⟨h.2, h.1⟩