```lean4
theorem disjunction_left_intro {P Q : Prop} (h : P) : P ∨ Q := by
  exact Or.inl h
```