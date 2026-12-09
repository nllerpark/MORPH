```lean4
theorem implication_transitivity {P Q R : Prop} (h1 : P → Q) (h2 : Q → R) : P → R := by
  intro hp
  exact h2 (h1 hp)
```