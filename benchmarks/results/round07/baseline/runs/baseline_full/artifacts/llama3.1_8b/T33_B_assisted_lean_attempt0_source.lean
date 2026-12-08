import Mathlib.Tactic

theorem implication_transitivity {P Q R : Prop} (h1 : P → Q) (h2 : Q → R) (hp : P) : R :=
  h2 (h1 hp)