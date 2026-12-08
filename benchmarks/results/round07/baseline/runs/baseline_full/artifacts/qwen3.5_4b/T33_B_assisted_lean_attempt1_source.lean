```lean4
theorem implication_transitivity {P Q R : Prop} : (P → Q) → (Q → R) → (P → R) := by
  intro h1 h2 hp
  exact h2 (h1 hp)
```