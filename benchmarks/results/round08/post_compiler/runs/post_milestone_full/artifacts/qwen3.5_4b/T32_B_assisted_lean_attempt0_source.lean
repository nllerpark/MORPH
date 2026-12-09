```lean4
theorem disjunction_left_intro {P Q : Prop} (h : P) : P ∨ Q := by
  intro h
  exact Or.inl h
```