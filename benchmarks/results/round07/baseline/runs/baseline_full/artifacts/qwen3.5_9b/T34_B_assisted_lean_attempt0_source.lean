import Init.Core

theorem conjunction_associativity_impl : ∀ (P Q R : Prop), ((P ∧ Q) ∧ R) → (P ∧ (Q ∧ R)) := by
  intro P Q R h
  cases h with
  | intro hpq hr =>
    cases hpq with
    | intro hp hq =>
      exact ⟨hp, ⟨hq, hr⟩⟩