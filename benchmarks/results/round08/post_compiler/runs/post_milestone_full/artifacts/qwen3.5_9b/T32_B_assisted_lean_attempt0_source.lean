import Mathlib.Tactic

theorem disjunction_left_intro (P Q : Prop) : P → P ∨ Q := by
  intro h
  exact Or.inl h