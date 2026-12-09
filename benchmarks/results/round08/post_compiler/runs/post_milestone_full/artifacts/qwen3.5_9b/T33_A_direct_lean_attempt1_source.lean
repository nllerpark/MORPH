theorem implication_transitivity (P Q R : Prop) : (P → Q) → (Q → R) → (P → R) := by
  intro h1 h2 h3
  exact h2 h3