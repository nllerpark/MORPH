import Lean

theorem conjunction_left_projection (P Q : Prop) (h : P ∧ Q) : P :=
by cases h with hP hQ; exact hP