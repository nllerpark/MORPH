import Lean

theorem implicationTransitivity (P Q R : Prop) :
  ((P → Q) → (Q → R)) → (P → R) :=
by
  intro h1
  intro h2
  intro p
  apply h2
  apply h1
  assumption
  assumption