import Lean

theorem conjunction_left_projection : ∀ (P Q : Prop), (P ∧ Q) → P
| P Q (and.intro HP HQ) => HP