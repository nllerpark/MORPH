import MorphDependentCore

/-!
Handwritten semantic bootstrap. Dependent pairs and subtypes are interpreted
in native Lean families. The production Nat/Fin/Pi wire grammar remains a
separate judgment with its own decoder and soundness theorem.
-/

universe u

namespace Morph.DependentCore

def sigmaTy {Γ : Ctx.{u}} {A : Ty Γ} (B : Ty (Ext Γ A)) : Ty Γ :=
  fun γ => Σ a : A γ, B ⟨γ, a⟩

def pair {Γ : Ctx.{u}} {A : Ty Γ} {B : Ty (Ext Γ A)}
    (a : Tm Γ A) (b : Tm Γ (appTy B a)) : Tm Γ (sigmaTy B) :=
  fun γ => ⟨a γ, b γ⟩

def first {Γ : Ctx.{u}} {A : Ty Γ} {B : Ty (Ext Γ A)} (p : Tm Γ (sigmaTy B)) :
    Tm Γ A :=
  fun γ => (p γ).1

def second {Γ : Ctx.{u}} {A : Ty Γ} {B : Ty (Ext Γ A)} (p : Tm Γ (sigmaTy B)) :
    Tm Γ (appTy B (first p)) :=
  fun γ => (p γ).2

theorem sigma_substitution {Γ Δ : Ctx.{u}} {A : Ty Γ}
    (B : Ty (Ext Γ A)) (σ : Sub Δ Γ) :
    sigmaTy (substTy B (liftSub σ A)) = substTy (sigmaTy B) σ := rfl

theorem pair_substitution {Γ Δ : Ctx.{u}} {A : Ty Γ} {B : Ty (Ext Γ A)}
    (a : Tm Γ A) (b : Tm Γ (appTy B a)) (σ : Sub Δ Γ) :
    pair (B := substTy B (liftSub σ A)) (substTm a σ) (substTm b σ) =
      substTm (pair (B := B) a b) σ := rfl

theorem sigma_roundtrip {Γ : Ctx.{u}} {A : Ty Γ} {B : Ty (Ext Γ A)}
    (p : Tm Γ (sigmaTy B)) :
    pair (B := B) (first p) (second p) = p := rfl

/-- A section of a pointwise Sigma family decomposes into two dependent sections. -/
def splitSigma {Γ : Ctx.{u}} {A : Ty Γ} {B : Ty (Ext Γ A)} (p : Tm Γ (sigmaTy B)) :
    Σ a : Tm Γ A, Tm Γ (appTy B a) :=
  ⟨first p, second p⟩

def joinSigma {Γ : Ctx.{u}} {A : Ty Γ} {B : Ty (Ext Γ A)}
    (parts : Σ a : Tm Γ A, Tm Γ (appTy B a)) : Tm Γ (sigmaTy B) :=
  pair parts.1 parts.2

theorem joinSigma_splitSigma {Γ : Ctx.{u}} {A : Ty Γ} {B : Ty (Ext Γ A)}
    (p : Tm Γ (sigmaTy B)) :
    joinSigma (splitSigma p) = p := sigma_roundtrip p

theorem splitSigma_joinSigma {Γ : Ctx.{u}} {A : Ty Γ} {B : Ty (Ext Γ A)}
    (parts : Σ a : Tm Γ A, Tm Γ (appTy B a)) :
    splitSigma (joinSigma parts) = parts := rfl

theorem sigma_sections_equivalence {Γ : Ctx.{u}} {A : Ty Γ} {B : Ty (Ext Γ A)} :
    Function.LeftInverse (@joinSigma Γ A B) (@splitSigma Γ A B) ∧
    Function.RightInverse (@joinSigma Γ A B) (@splitSigma Γ A B) :=
  ⟨joinSigma_splitSigma, splitSigma_joinSigma⟩

def subtypeTy {Γ : Ctx.{u}} {A : Ty Γ} (P : Ext Γ A → Prop) : Ty Γ :=
  fun γ => {a : A γ // P ⟨γ, a⟩}

def pack {Γ : Ctx.{u}} {A : Ty Γ} {P : Ext Γ A → Prop}
    (a : Tm Γ A) (h : ∀ γ, P ⟨γ, a γ⟩) : Tm Γ (subtypeTy P) :=
  fun γ => ⟨a γ, h γ⟩

theorem subtype_substitution {Γ Δ : Ctx.{u}} {A : Ty Γ}
    (P : Ext Γ A → Prop) (σ : Sub Δ Γ) :
    subtypeTy (fun δ => P (liftSub σ A δ)) = substTy (subtypeTy P) σ := rfl

theorem pack_substitution {Γ Δ : Ctx.{u}} {A : Ty Γ} {P : Ext Γ A → Prop}
    (a : Tm Γ A) (h : ∀ γ, P ⟨γ, a γ⟩) (σ : Sub Δ Γ) :
    pack (P := fun δ => P (liftSub σ A δ)) (substTm a σ) (fun δ => h (σ δ)) =
      substTm (pack a h) σ := rfl

theorem subtype_proof_irrelevance {Γ : Ctx.{u}} {A : Ty Γ} {P : Ext Γ A → Prop}
    (a : Tm Γ A) (h k : ∀ γ, P ⟨γ, a γ⟩) :
    pack a h = pack a k := rfl

theorem subtype_roundtrip {Γ : Ctx.{u}} {A : Ty Γ} {P : Ext Γ A → Prop}
    (p : Tm Γ (subtypeTy P)) :
    pack (P := P) (fun γ => (p γ).1) (fun γ => (p γ).2) = p := rfl

/-- A section of pointwise subtypes is a section satisfying the predicate pointwise. -/
def splitSubtype {Γ : Ctx.{u}} {A : Ty Γ} {P : Ext Γ A → Prop}
    (p : Tm Γ (subtypeTy P)) : {a : Tm Γ A // ∀ γ, P ⟨γ, a γ⟩} :=
  ⟨fun γ => (p γ).1, fun γ => (p γ).2⟩

def joinSubtype {Γ : Ctx.{u}} {A : Ty Γ} {P : Ext Γ A → Prop}
    (parts : {a : Tm Γ A // ∀ γ, P ⟨γ, a γ⟩}) : Tm Γ (subtypeTy P) :=
  pack parts.1 parts.2

theorem joinSubtype_splitSubtype {Γ : Ctx.{u}} {A : Ty Γ} {P : Ext Γ A → Prop}
    (p : Tm Γ (subtypeTy P)) :
    joinSubtype (splitSubtype p) = p := subtype_roundtrip p

theorem splitSubtype_joinSubtype {Γ : Ctx.{u}} {A : Ty Γ} {P : Ext Γ A → Prop}
    (parts : {a : Tm Γ A // ∀ γ, P ⟨γ, a γ⟩}) :
    splitSubtype (joinSubtype parts) = parts := rfl

theorem subtype_sections_equivalence {Γ : Ctx.{u}} {A : Ty Γ} {P : Ext Γ A → Prop} :
    Function.LeftInverse (@joinSubtype Γ A P) (@splitSubtype Γ A P) ∧
    Function.RightInverse (@joinSubtype Γ A P) (@splitSubtype Γ A P) :=
  ⟨joinSubtype_splitSubtype, splitSubtype_joinSubtype⟩

end Morph.DependentCore
