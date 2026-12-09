import tactic

theorem disjunction_left_introduction : ∀ P Q : Prop, P → (P ∨ Q) :=
λ P Q hP, or.inl hP