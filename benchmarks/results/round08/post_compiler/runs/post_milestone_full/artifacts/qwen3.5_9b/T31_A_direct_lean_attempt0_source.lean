theorem conj_left_proj (P Q : Prop) : (P ∧ Q) → P := by
  intro h
  exact h.left