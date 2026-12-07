import Std

/-!
# MORPH Mathematical Linguistics: Lambek Calculus, Montague Semantics & Categorical Unification

Formalizes:
1. Noncommutative Lambek calculus (`LCat`, `LambekSeq`) with directional slashes `A \ B`, `A / B`,
   and resource-sensitive tensor product `A ⊗ B`.
2. Residuation bijections (`left_residuation`, `right_residuation`).
3. Montague compositional semantics (`interpCat`, `interpSeq`) mapping grammatical derivations
   to typed semantic objects in Lean's type theory (`Type 0`).
4. Strict compositionality (`compositionality_rdiv`, `compositionality_ldiv`).
5. Explicit counterexample proving grammatical well-formedness ≠ logical validity
   (`grammatical_not_logically_valid`).
6. Categorical unification (`SemHom`, identity/associativity laws, functorial compilation).

Zero `sorry`, zero `admit`, zero custom axioms.
-/

namespace Morph.Linguistics

/-! ## 1. Grammatical Categories for Mathematical Discourse -/

inductive LCat where
  | term      : LCat
  | prop      : LCat
  | binder    : LCat
  | hyp       : LCat
  | thmRef    : LCat
  | step      : LCat
  | block     : LCat
  | ldiv      : LCat → LCat → LCat -- A \ B
  | rdiv      : LCat → LCat → LCat -- A / B
  | prod      : LCat → LCat → LCat -- A ⊗ B
  deriving Repr, DecidableEq

/-- Explicit type bijection (standalone replacement for Mathlib `Equiv`). -/
structure Bijection (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-! ## 2. Proof-Relevant Noncommutative Lambek Sequent Calculus -/

inductive LambekSeq : List LCat → LCat → Type where
  | ax (A : LCat) : LambekSeq [A] A
  | rdivR {Γ : List LCat} {A B : LCat} :
      LambekSeq (Γ ++ [B]) A → LambekSeq Γ (.rdiv A B)
  | rdivL {Γ Δ Λ : List LCat} {A B C : LCat} :
      LambekSeq Δ B → LambekSeq (Γ ++ ([A] ++ Λ)) C →
      LambekSeq (Γ ++ ([.rdiv A B] ++ (Δ ++ Λ))) C
  | ldivR {Γ : List LCat} {A B : LCat} :
      LambekSeq (A :: Γ) B → LambekSeq Γ (.ldiv A B)
  | ldivL {Γ Δ Λ : List LCat} {A B C : LCat} :
      LambekSeq Δ A → LambekSeq (Γ ++ ([B] ++ Λ)) C →
      LambekSeq (Γ ++ (Δ ++ ([.ldiv A B] ++ Λ))) C
  | prodR {Γ Δ : List LCat} {A B : LCat} :
      LambekSeq Γ A → LambekSeq Δ B → LambekSeq (Γ ++ Δ) (.prod A B)
  | prodL {Γ Λ : List LCat} {A B C : LCat} :
      LambekSeq (Γ ++ ([A, B] ++ Λ)) C → LambekSeq (Γ ++ ([.prod A B] ++ Λ)) C

/-- Forward functional application (`A / B, B ⊢ A`). -/
def appRdiv (A B : LCat) : LambekSeq [.rdiv A B, B] A :=
  LambekSeq.rdivL (Γ := []) (Δ := [B]) (Λ := []) (LambekSeq.ax B) (LambekSeq.ax A)

/-- Backward functional application (`A, A \ B ⊢ B`). -/
def appLdiv (A B : LCat) : LambekSeq [A, .ldiv A B] B :=
  LambekSeq.ldivL (Γ := []) (Δ := [A]) (Λ := []) (LambekSeq.ax A) (LambekSeq.ax B)

/-- Mathematical discourse derivation: "Therefore" (`step / prop`) + `prop` ⊢ `step`. -/
def deriveTherefore : LambekSeq [.rdiv .step .prop, .prop] .step :=
  appRdiv .step .prop

/-- Binary connective derivation: `prop`, `(prop \ prop) / prop`, `prop` ⊢ `prop`. -/
def deriveBinaryConn : LambekSeq [.prop, .rdiv (.ldiv .prop .prop) .prop, .prop] .prop :=
  LambekSeq.rdivL (Γ := [.prop]) (Δ := [.prop]) (Λ := []) (LambekSeq.ax .prop) (appLdiv .prop .prop)

/-! ## 3. Montague Compositional Semantic Interpretation -/

/-- Concrete Montague semantic type assignment (all in `Type 0`). -/
def interpCat : LCat → Type
  | .term      => Int
  | .prop      => Prop
  | .binder    => String
  | .hyp       => Prop
  | .thmRef    => Prop → Prop
  | .step      => Prop
  | .block     => List Prop
  | .ldiv A B  => interpCat A → interpCat B
  | .rdiv A B  => interpCat B → interpCat A
  | .prod A B  => interpCat A × interpCat B

/-- Semantic interpretation of a noncommutative context `Γ`. -/
def interpCtx : List LCat → Type
  | [] => Unit
  | A :: Γ => interpCat A × interpCtx Γ

def splitCtx {Γ Δ : List LCat} : interpCtx (Γ ++ Δ) → interpCtx Γ × interpCtx Δ :=
  match Γ with
  | [] => fun x => ((), x)
  | _ :: _ => fun (a, rest) =>
      let (g, d) := splitCtx rest
      ((a, g), d)

def joinCtx {Γ Δ : List LCat} : interpCtx Γ → interpCtx Δ → interpCtx (Γ ++ Δ) :=
  match Γ with
  | [] => fun _ d => d
  | _ :: _ => fun (a, g) d => (a, joinCtx g d)

/-- **Montague Compositional Semantics of Lambek Derivations**. -/
def interpSeq {Γ : List LCat} {A : LCat} : LambekSeq Γ A → interpCtx Γ → interpCat A
  | .ax _ => fun (a, _) => a
  | .rdivR d => fun g b => interpSeq d (joinCtx g (b, ()))
  | .rdivL (Γ := Γ) (Δ := Δ) (Λ := Λ) (A := A') (B := B') dB dC => fun ctx =>
      let (g, rest1) := splitCtx (Γ := Γ) (Δ := [LCat.rdiv A' B'] ++ (Δ ++ Λ)) ctx
      let (f, rest2) := rest1
      let (d, l) := splitCtx (Γ := Δ) (Δ := Λ) rest2
      let bVal := interpSeq dB d
      let aVal := f bVal
      interpSeq dC (joinCtx g (aVal, l))
  | .ldivR d => fun g a => interpSeq d (a, g)
  | .ldivL (Γ := Γ) (Δ := Δ) (Λ := Λ) (A := A') (B := B') dA dC => fun ctx =>
      let (g, rest1) := splitCtx (Γ := Γ) (Δ := Δ ++ ([LCat.ldiv A' B'] ++ Λ)) ctx
      let (d, rest2) := splitCtx (Γ := Δ) (Δ := [LCat.ldiv A' B'] ++ Λ) rest1
      let (f, l) := rest2
      let aVal := interpSeq dA d
      let bVal := f aVal
      interpSeq dC (joinCtx g (bVal, l))
  | .prodR (Γ := Γ) (Δ := Δ) dA dB => fun ctx =>
      let (g, d) := splitCtx (Γ := Γ) (Δ := Δ) ctx
      (interpSeq dA g, interpSeq dB d)
  | .prodL (Γ := Γ) (Λ := Λ) (A := A') (B := B') dC => fun ctx =>
      let (g, rest1) := splitCtx (Γ := Γ) (Δ := [LCat.prod A' B'] ++ Λ) ctx
      let ((a, b), l) := rest1
      interpSeq dC (joinCtx g (a, (b, l)))

/-! ## 4. Compositionality, Residuation & Non-Validity Counterexample -/

/-- **Strict Compositionality for Right Application (`A / B`)**. -/
theorem compositionality_rdiv (A B : LCat) (f : interpCat (.rdiv A B)) (b : interpCat B) :
    interpSeq (appRdiv A B) (f, (b, ())) = f b := rfl

/-- **Strict Compositionality for Left Application (`A \ B`)**. -/
theorem compositionality_ldiv (A B : LCat) (a : interpCat A) (f : interpCat (.ldiv A B)) :
    interpSeq (appLdiv A B) (a, (f, ())) = f a := rfl

/-- **Left Residuation**: `(A ⊗ B → C) ≃ (B → (A \ C))`. -/
def left_residuation (A B C : LCat) :
    Bijection (interpCat (.prod A B) → interpCat C) (interpCat B → interpCat (.ldiv A C)) where
  toFun f b a := f (a, b)
  invFun g p := g p.2 p.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Right Residuation**: `(A ⊗ B → C) ≃ (A → (C / B))`. -/
def right_residuation (A B C : LCat) :
    Bijection (interpCat (.prod A B) → interpCat C) (interpCat A → interpCat (.rdiv C B)) where
  toFun f a b := f (a, b)
  invFun g p := g p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Counterexample: Grammatical Well-Formedness ≠ Logical Validity**.
    "Therefore False" has a valid Lambek derivation yielding a well-typed proposition,
    yet its semantic denotation is `False` (unprovable). -/
theorem grammatical_not_logically_valid :
    ∃ (d : LambekSeq [.rdiv .step .prop, .prop] .step)
      (ctx : interpCtx [.rdiv .step .prop, .prop]),
      ¬ interpSeq d ctx := by
  refine ⟨deriveTherefore, (id, (False, ())), ?_⟩
  intro h
  exact h

/-! ## 5. Category-Theoretic Unification (Functorial Semantic Compilation) -/

abbrev SemHom (A B : LCat) : Type := interpCat A → interpCat B

def semId (A : LCat) : SemHom A A := fun x => x
def semComp {A B C : LCat} (g : SemHom B C) (f : SemHom A B) : SemHom A C := fun x => g (f x)

theorem sem_id_comp {A B : LCat} (f : SemHom A B) : semComp (semId B) f = f := rfl
theorem sem_comp_id {A B : LCat} (f : SemHom A B) : semComp f (semId A) = f := rfl
theorem sem_comp_assoc {A B C D : LCat} (h : SemHom C D) (g : SemHom B C) (f : SemHom A B) :
    semComp h (semComp g f) = semComp (semComp h g) f := rfl

def compileUnary {A B : LCat} (d : LambekSeq [A] B) : SemHom A B :=
  fun a => interpSeq d (a, ())

theorem compile_preserves_id (A : LCat) : compileUnary (LambekSeq.ax A) = semId A := rfl

end Morph.Linguistics
