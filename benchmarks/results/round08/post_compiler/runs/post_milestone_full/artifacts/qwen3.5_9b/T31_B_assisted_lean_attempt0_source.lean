import Init.Core

theorem conjunction_left_projection (P Q : Prop) : (P ∧ Q) → P := by
  intro h
  exact h.1