theorem implication_transitivity (P Q R : Prop) : (P → Q) → (Q → R) → (P → R) := by
  intro h1 h2
  intro hp
  exact h2 (h1 hp)