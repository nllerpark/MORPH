import MorphScopedLogic

namespace Morph.IndependentAudit
open Morph.ScopedLogic

/-- A stronger observational semantics uses all Type-valued interpretations,
not only proof-irrelevant Prop interpretations. -/
def ObservationalEq (s t : Term e Γ A) : Prop :=
  ∀ (v : Nat → Type) (η : Env v Γ), compile η s = compile η t

theorem observational_refl (t : Term e Γ A) : ObservationalEq t t :=
  fun _ _ => rfl

theorem observational_symm {s t : Term e Γ A}
    (h : ObservationalEq s t) : ObservationalEq t s :=
  fun v η => (h v η).symm

theorem observational_trans {s t r : Term e Γ A}
    (h : ObservationalEq s t) (k : ObservationalEq t r) : ObservationalEq s r :=
  fun v η => (h v η).trans (k v η)

def observationalSetoid (e : Bool) (Γ : List Formula) (A : Formula) :
    Setoid (Term e Γ A) :=
  ⟨ObservationalEq, observational_refl, observational_symm, observational_trans⟩

def leftProjection : Term false [.atom 0, .atom 0] (.atom 0) := .var .here
def rightProjection : Term false [.atom 0, .atom 0] (.atom 0) := .var (.there .here)

theorem prop_semantics_collapses_projections : SemEquiv leftProjection rightProjection :=
  fun _ _ => rfl

theorem type_semantics_distinguishes_projections :
    ¬ ObservationalEq leftProjection rightProjection := by
  intro h
  let v : Nat → Type := fun _ => Bool
  let η₀ : Env v [] := fun x => nomatch x
  let η₁ : Env v [.atom 0] := extend (A := .atom 0) η₀ false
  let η : Env v [.atom 0, .atom 0] := extend (A := .atom 0) η₁ true
  have bad := h v η
  change true = false at bad
  cases bad

theorem compile_embed (η : Env v Γ) (t : Term false Γ A) :
    compile η (embed t) = compile η t := by
  induction t with
  | var x => rfl
  | lam body ih =>
    funext a
    exact ih (extend η a)
  | app f a ihf iha =>
    change compile η (embed f) (compile η (embed a)) = compile η f (compile η a)
    rw [ihf, iha]
  | truth h => nomatch h

theorem embed_observational_iff (s t : Term false Γ A) :
    ObservationalEq (embed s) (embed t) ↔ ObservationalEq s t := by
  constructor <;> intro h v η
  · simpa only [compile_embed] using h v η
  · simpa only [compile_embed] using h v η

#print axioms compile_embed
#print axioms embed_observational_iff
#print axioms prop_semantics_collapses_projections
#print axioms type_semantics_distinguishes_projections
end Morph.IndependentAudit
