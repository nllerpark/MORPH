import Mathlib.Tactic

theorem disjunction_left_introduction : ∀ P Q : Prop, P → P ∨ Q :=
λ P Q h, Or.inl h