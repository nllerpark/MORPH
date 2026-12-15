/-!
# A genuinely dependent semantic core for MORPH

This module is deliberately separate from `MorphDependent`. Contexts are
environment types, types are native Lean families over contexts, and terms
are sections of those families. The model supports dependent `Pi` codomains
and `Fin n`; substitution is environment reindexing. It is a semantic core,
not yet a syntax decoder or a Python-to-Lean refinement theorem.
-/

universe u v

namespace Morph.DependentCore

/-- A context is an environment type. Its universe is explicit and
polymorphic; all types and evidence in a context live in `Type u`. -/
abbrev Ctx := Type u

/-- A dependent type over a context. -/
abbrev Ty (Γ : Ctx) := Γ → Type u

/-- A well-typed semantic term is a section of its type family. -/
abbrev Tm (Γ : Ctx) (A : Ty Γ) := (γ : Γ) → A γ

/-- A context substitution maps target environments to source environments. -/
abbrev Sub (Δ Γ : Ctx) := Δ → Γ

/-- Context extension by a dependent family. -/
abbrev Ext (Γ : Ctx) (A : Ty Γ) := Σ γ : Γ, A γ

def identitySub {Γ : Ctx} : Sub Γ Γ := id

def composeSub {Γ Δ Ξ : Ctx} (σ : Sub Δ Γ) (τ : Sub Ξ Δ) : Sub Ξ Γ :=
  σ ∘ τ

/-- Type substitution is pullback along an environment map. -/
def substTy {Γ Δ : Ctx} (A : Ty Γ) (σ : Sub Δ Γ) : Ty Δ :=
  fun δ => A (σ δ)

/-- Term substitution is the corresponding pullback of a section. -/
def substTm {Γ Δ : Ctx} {A : Ty Γ} (t : Tm Γ A) (σ : Sub Δ Γ) :
    Tm Δ (substTy A σ) :=
  fun δ => t (σ δ)

/-- Renaming is substitution restricted to a context map. The semantic core
keeps one implementation so binder lifting and composition cannot diverge. -/
abbrev renameTy {Γ Δ : Ctx} (A : Ty Γ) (ρ : Sub Δ Γ) : Ty Δ :=
  substTy A ρ

abbrev renameTm {Γ Δ : Ctx} {A : Ty Γ} (t : Tm Γ A) (ρ : Sub Δ Γ) :
    Tm Δ (renameTy A ρ) :=
  substTm t ρ

/-- Lift a substitution through one dependent binder, preserving the new
bound value and substituting only the context prefix. -/
def liftSub {Γ Δ : Ctx} (σ : Sub Δ Γ) (A : Ty Γ) :
    Sub (Ext Δ (substTy A σ)) (Ext Γ A)
  | ⟨δ, value⟩ => ⟨σ δ, value⟩

/-- Lifting carries the newly bound value unchanged, so it cannot capture it
as an old context variable. -/
theorem liftSub_preserves_bound_value {Γ Δ : Ctx} (σ : Sub Δ Γ)
    (A : Ty Γ) (pair : Ext Δ (substTy A σ)) :
    (liftSub σ A pair).2 = pair.2 := rfl

theorem liftSub_renames_prefix {Γ Δ : Ctx} (σ : Sub Δ Γ)
    (A : Ty Γ) (pair : Ext Δ (substTy A σ)) :
    (liftSub σ A pair).1 = σ pair.1 := rfl

theorem substTy_identity {Γ : Ctx} (A : Ty Γ) :
    substTy A identitySub = A := rfl

theorem substTm_identity {Γ : Ctx} {A : Ty Γ} (t : Tm Γ A) :
    substTm t identitySub = t := rfl

theorem substTy_composition {Γ Δ Ξ : Ctx} (A : Ty Γ)
    (σ : Sub Δ Γ) (τ : Sub Ξ Δ) :
    substTy A (composeSub σ τ) = substTy (substTy A σ) τ := rfl

theorem substTm_composition {Γ Δ Ξ : Ctx} {A : Ty Γ} (t : Tm Γ A)
    (σ : Sub Δ Γ) (τ : Sub Ξ Δ) :
    substTm t (composeSub σ τ) = substTm (substTm t σ) τ := rfl

theorem renameTy_identity {Γ : Ctx} (A : Ty Γ) :
    renameTy A identitySub = A := substTy_identity A

theorem renameTm_composition {Γ Δ Ξ : Ctx} {A : Ty Γ} (t : Tm Γ A)
    (ρ : Sub Δ Γ) (κ : Sub Ξ Δ) :
    renameTm t (composeSub ρ κ) = renameTm (renameTm t ρ) κ := rfl

theorem liftSub_identity {Γ : Ctx} (A : Ty Γ) :
    liftSub identitySub A = identitySub := by
  funext pair
  cases pair
  rfl

theorem liftSub_composition {Γ Δ Ξ : Ctx} (A : Ty Γ)
    (σ : Sub Δ Γ) (τ : Sub Ξ Δ) :
    liftSub (composeSub σ τ) A =
      composeSub (liftSub σ A) (liftSub τ (substTy A σ)) := by
  funext pair
  cases pair
  rfl

/-- Weakening inserts a new context component and projects it away when
reading an old type or term. -/
def weakenSub {Γ : Ctx} (A : Ty Γ) : Sub (Ext Γ A) Γ := Sigma.fst

def weakenTy {Γ : Ctx} (A B : Ty Γ) : Ty (Ext Γ A) :=
  substTy B (weakenSub A)

def weakenTm {Γ : Ctx} {A B : Ty Γ} (t : Tm Γ B) :
    Tm (Ext Γ A) (weakenTy A B) :=
  substTm t (weakenSub A)

theorem weakenTy_substitution {Γ Δ : Ctx} (A : Ty Γ) (B : Ty Γ)
    (σ : Sub Δ Γ) :
    weakenTy (substTy A σ) (substTy B σ) =
      substTy B (fun pair : Ext Δ (substTy A σ) => σ pair.1) := rfl

theorem weakenTm_substitution {Γ Δ : Ctx} {A B : Ty Γ}
    (t : Tm Γ B) (σ : Sub Δ Γ) :
    weakenTm (A := substTy A σ) (substTm t σ) =
      substTm t (fun pair : Ext Δ (substTy A σ) => σ pair.1) := rfl

theorem weakening_is_substitution {Γ : Ctx} {A B : Ty Γ}
    (t : Tm Γ B) : weakenTm (A := A) t = substTm t (weakenSub A) := rfl

/-- The constant natural-number family. -/
def natTy {Γ : Ctx} : Ty Γ := fun _ => Nat

/-- A genuinely index-dependent finite type. -/
def finTy {Γ : Ctx} (index : Tm Γ natTy) : Ty Γ :=
  fun γ => Fin (index γ)

/-- Dependent function space over a context extension. -/
def piTy {Γ : Ctx} {A : Ty Γ} (B : Ty (Ext Γ A)) : Ty Γ :=
  fun γ => (x : A γ) → B ⟨γ, x⟩

/-- The result family obtained by applying a dependent function to a term. -/
def appTy {Γ : Ctx} {A : Ty Γ} (B : Ty (Ext Γ A)) (a : Tm Γ A) : Ty Γ :=
  fun γ => B ⟨γ, a γ⟩

/-- Dependent abstraction. The body is typed in the extended context. -/
def lam {Γ : Ctx} {A : Ty Γ} {B : Ty (Ext Γ A)}
    (body : Tm (Ext Γ A) B) : Tm Γ (piTy B) :=
  fun γ x => body ⟨γ, x⟩

/-- Dependent application, whose result type substitutes the actual argument
into the codomain family. -/
def app {Γ : Ctx} {A : Ty Γ} {B : Ty (Ext Γ A)}
    (function : Tm Γ (piTy B)) (argument : Tm Γ A) :
    Tm Γ (appTy B argument) :=
  fun γ => function γ (argument γ)

theorem piTy_substitution {Γ Δ : Ctx} {A : Ty Γ}
    (B : Ty (Ext Γ A)) (σ : Sub Δ Γ) :
    piTy (substTy B (liftSub σ A)) =
      substTy (piTy B) σ := rfl

theorem appTy_substitution {Γ Δ : Ctx} {A : Ty Γ}
    (B : Ty (Ext Γ A)) (a : Tm Γ A) (σ : Sub Δ Γ) :
    appTy (substTy B (liftSub σ A)) (substTm a σ) =
      substTy (appTy B a) σ := rfl

theorem app_substitution {Γ Δ : Ctx} {A : Ty Γ}
    {B : Ty (Ext Γ A)} (f : Tm Γ (piTy B)) (a : Tm Γ A)
    (σ : Sub Δ Γ) :
    app ((piTy_substitution B σ).symm ▸ substTm f σ) (substTm a σ) =
      (appTy_substitution B a σ) ▸ substTm (app f a) σ := by
  rfl

theorem lam_substitution {Γ Δ : Ctx} {A : Ty Γ}
    {B : Ty (Ext Γ A)} (body : Tm (Ext Γ A) B) (σ : Sub Δ Γ) :
    lam (substTm body (liftSub σ A)) = substTm (lam body) σ := rfl

/-- Dictionary evidence pairs an exact class tag with a witness at an exact
dependent carrier. The carrier is an index of the evidence type, not inferred
from the tag. -/
abbrev Dictionary (Γ : Ctx) (A : Ty Γ) := String × Tm Γ A

def substDictionary {Γ Δ : Ctx} {A : Ty Γ} (d : Dictionary Γ A)
    (σ : Sub Δ Γ) : Dictionary Δ (substTy A σ) :=
  (d.1, substTm d.2 σ)

theorem substDictionary_tag {Γ Δ : Ctx} {A : Ty Γ} (d : Dictionary Γ A)
    (σ : Sub Δ Γ) : (substDictionary d σ).1 = d.1 := rfl

theorem substDictionary_composition {Γ Δ Ξ : Ctx} {A : Ty Γ}
    (d : Dictionary Γ A) (σ : Sub Δ Γ) (τ : Sub Ξ Δ) :
    substDictionary (substDictionary d σ) τ =
      substDictionary d (composeSub σ τ) := rfl

/-- The Nat-indexed family itself shows substitution changes the resulting
type: replacing an index variable by `3` yields `Fin 3`, while replacing it
by `0` yields `Fin 0`. -/
def indexContextType : Ty Nat := fun n => Fin n

theorem substitute_index_three :
    substTy indexContextType (fun _ : Unit => 3) () = Fin 3 := rfl

theorem substitute_index_zero :
    substTy indexContextType (fun _ : Unit => 0) () = Fin 0 := rfl

theorem fin_three_ne_fin_zero : Fin 3 ≠ Fin 0 := by
  intro h
  have impossible : Fin 0 := h ▸ (⟨0, by decide⟩ : Fin 3)
  exact Fin.elim0 impossible

/-- A dependent Pi example with codomain `Fin (index + 1)`. -/
def successorFinFamily : Ty (Ext Unit natTy) :=
  fun pair => Fin (Nat.succ (show Nat from pair.2))

def successorFinFunction : Tm Unit (piTy successorFinFamily) :=
  fun _ n => ⟨0, Nat.succ_pos n⟩

def three : Tm Unit natTy := fun _ => (2 : Nat)

theorem dependent_application_changes_result_type :
    appTy successorFinFamily three () = Fin 3 := rfl

/-- An inhabitant cannot be transported to an empty finite codomain without
changing its type; this is a small negative type-safety check. -/
theorem no_term_in_fin_zero :
    Tm Unit (fun _ => Fin 0) → False := by
  intro term
  exact Fin.elim0 (term ())

/-! ## De Bruijn Nat syntax interpreted by the dependent core

The syntax context is a finite vector of Nat binders. Its interpretation is
the environment type `Fin n → Nat`; all semantic types and terms below reuse
`Ctx`, `Ty`, `Tm`, `natTy`, `finTy`, and `substTy` from this module.
-/

abbrev NatEnv (n : Nat) := Fin n → Nat

inductive NatExpr : Nat → Type where
  | var {n : Nat} : Fin n → NatExpr n
  | literal {n : Nat} : Nat → NatExpr n
  | successor {n : Nat} : NatExpr n → NatExpr n
  | add {n : Nat} : NatExpr n → NatExpr n → NatExpr n
  deriving DecidableEq, Repr

def lookupNatEnv {n : Nat} (environment : NatEnv n) (index : Fin n) : Nat :=
  environment index

def evalNatExpr {n : Nat} : NatExpr n → Tm (NatEnv n) natTy
  | .var index => fun environment => lookupNatEnv environment index
  | .literal value => fun _ => value
  | .successor expression => fun environment => Nat.succ (evalNatExpr expression environment)
  | .add left right => fun environment =>
      Nat.add (show Nat from evalNatExpr left environment)
        (show Nat from evalNatExpr right environment)

def renameNatExpr {n m : Nat} (ρ : Fin n → Fin m) :
    NatExpr n → NatExpr m
  | .var index => .var (ρ index)
  | .literal value => .literal value
  | .successor expression => .successor (renameNatExpr ρ expression)
  | .add left right =>
      .add (renameNatExpr ρ left) (renameNatExpr ρ right)

def renameNatEnv {n m : Nat} (ρ : Fin n → Fin m) :
    Sub (NatEnv m) (NatEnv n) :=
  fun environment index => environment (ρ index)

/-- Lookup commutes with finite de Bruijn renaming. -/
theorem lookupNatEnv_renaming {n m : Nat} (ρ : Fin n → Fin m)
    (environment : NatEnv m) (index : Fin n) :
    lookupNatEnv (renameNatEnv ρ environment) index =
      lookupNatEnv environment (ρ index) := rfl

/-- Renaming the syntax agrees with environment reindexing in the core. -/
theorem evalNatExpr_renaming {n m : Nat} (ρ : Fin n → Fin m)
    (expression : NatExpr n) :
    evalNatExpr (renameNatExpr ρ expression) =
      substTm (evalNatExpr expression) (renameNatEnv ρ) := by
  induction expression with
  | var index => rfl
  | literal value => rfl
  | successor expression ih =>
      funext environment
      simp [renameNatExpr, evalNatExpr, substTm, ih]
      rfl
  | add left right ihLeft ihRight =>
      funext environment
      simp [renameNatExpr, evalNatExpr, substTm, ihLeft, ihRight]
      rfl

/- A Python stable binder identity enters this de Bruijn fragment only after
the resolver carries a total identity/index correspondence and rejects
shadowed identities. -/
structure StableIdScope (n : Nat) where
  identity : Fin n → String
  resolve : String → Option (Fin n)
  resolves_identity : ∀ index, resolve (identity index) = some index
  identities_injective : Function.Injective identity

def decodeStableNatVariable {n : Nat} (scope : StableIdScope n)
    (identity : String) : Option (NatExpr n) :=
  (scope.resolve identity).map NatExpr.var

theorem stable_id_lookup_correspondence {n : Nat} (scope : StableIdScope n)
    (index : Fin n) :
    decodeStableNatVariable scope (scope.identity index) =
      some (.var index) := by
  simp [decodeStableNatVariable, scope.resolves_identity]

theorem deBruijn_var_semantics {n : Nat} (index : Fin n)
    (environment : NatEnv n) :
    evalNatExpr (.var index) environment = lookupNatEnv environment index := rfl

abbrev NatSubstitution (m n : Nat) := Fin n → NatExpr m

/-- Extend a finite Nat environment with the newest binder at de Bruijn index 0. -/
def extendNatEnv {n : Nat} (environment : NatEnv n) (value : Nat) : NatEnv (n + 1) :=
  fun index => Fin.cases value environment index

/-- Remove the newest Nat binder from an extended finite environment. -/
def dropNewestNatEnv {n : Nat} (environment : NatEnv (n + 1)) : NatEnv n :=
  fun index => environment index.succ

theorem dropNewestNatEnv_extend {n : Nat} (environment : NatEnv n) (value : Nat) :
    dropNewestNatEnv (extendNatEnv environment value) = environment := by
  funext index
  rfl

theorem renameNatEnv_succ_extend {n : Nat} (environment : NatEnv n) (value : Nat) :
    renameNatEnv Fin.succ (extendNatEnv environment value) = environment := by
  funext index
  rfl

theorem extendNatEnv_zero {n : Nat} (environment : NatEnv n) (value : Nat) :
    extendNatEnv environment value 0 = value := rfl

def liftNatSubstitution {m n : Nat} (σ : NatSubstitution m n) :
    NatSubstitution (m + 1) (n + 1) :=
  fun index => Fin.cases (.var ⟨0, Nat.succ_pos m⟩)
    (fun oldIndex => renameNatExpr Fin.succ (σ oldIndex)) index

def substituteNatExpr {m n : Nat} (substitution : NatSubstitution m n) :
    NatExpr n → NatExpr m
  | .var index => substitution index
  | .literal value => .literal value
  | .successor expression => .successor (substituteNatExpr substitution expression)
  | .add left right =>
      .add (substituteNatExpr substitution left) (substituteNatExpr substitution right)

def composeNatSubstitution {l m n : Nat} (τ : NatSubstitution l m)
    (σ : NatSubstitution m n) : NatSubstitution l n :=
  fun index => substituteNatExpr τ (σ index)

theorem substituteNatExpr_rename_succ {l m : Nat} (τ : NatSubstitution l m)
    (expression : NatExpr m) :
    substituteNatExpr (liftNatSubstitution τ) (renameNatExpr Fin.succ expression) =
      renameNatExpr Fin.succ (substituteNatExpr τ expression) := by
  induction expression with
  | var index => simp [substituteNatExpr, liftNatSubstitution, renameNatExpr]
  | literal value => rfl
  | successor expression ih => simp [substituteNatExpr, renameNatExpr, ih]
  | add left right ihLeft ihRight =>
      simp [substituteNatExpr, renameNatExpr, ihLeft, ihRight]

theorem liftNatSubstitution_composition {l m n : Nat}
    (τ : NatSubstitution l m) (σ : NatSubstitution m n) :
    liftNatSubstitution (composeNatSubstitution τ σ) =
      composeNatSubstitution (liftNatSubstitution τ) (liftNatSubstitution σ) := by
  funext index
  refine Fin.cases ?_ (fun oldIndex => ?_) index
  · rfl
  · exact (substituteNatExpr_rename_succ τ (σ oldIndex)).symm

theorem substituteNatExpr_composition {l m n : Nat}
    (τ : NatSubstitution l m) (σ : NatSubstitution m n)
    (expression : NatExpr n) :
    substituteNatExpr τ (substituteNatExpr σ expression) =
      substituteNatExpr (composeNatSubstitution τ σ) expression := by
  induction expression with
  | var index => rfl
  | literal value => rfl
  | successor expression ih => simp [substituteNatExpr, ih]
  | add left right ihLeft ihRight =>
      simp [substituteNatExpr, ihLeft, ihRight]

def interpretNatSubstitution {m n : Nat} (substitution : NatSubstitution m n) :
    Sub (NatEnv m) (NatEnv n) :=
  fun environment index => evalNatExpr (substitution index) environment

/-- The lifted substitution preserves the newly bound value and substitutes
the old prefix through the tail environment. -/
theorem interpretLiftedNatSubstitution {m n : Nat}
    (σ : NatSubstitution m n) (environment : NatEnv m) (value : Nat) :
    interpretNatSubstitution (liftNatSubstitution σ) (extendNatEnv environment value) =
      extendNatEnv (interpretNatSubstitution σ environment) value := by
  funext index
  refine Fin.cases ?_ (fun oldIndex => ?_) index
  · simp [interpretNatSubstitution, liftNatSubstitution, evalNatExpr,
      lookupNatEnv, extendNatEnv]
  · change evalNatExpr (renameNatExpr Fin.succ (σ oldIndex))
        (extendNatEnv environment value) = evalNatExpr (σ oldIndex) environment
    rw [evalNatExpr_renaming]
    change evalNatExpr (σ oldIndex)
        (renameNatEnv Fin.succ (extendNatEnv environment value)) =
      evalNatExpr (σ oldIndex) environment
    rw [renameNatEnv_succ_extend]

/-- Simultaneous syntactic substitution commutes with semantic evaluation.
This is proved by structural induction, including both operands of addition. -/
theorem evalNatExpr_substitution {m n : Nat} (substitution : NatSubstitution m n)
    (expression : NatExpr n) :
    evalNatExpr (substituteNatExpr substitution expression) =
      substTm (evalNatExpr expression) (interpretNatSubstitution substitution) := by
  induction expression with
  | var index => rfl
  | literal value => rfl
  | successor expression ih =>
      funext environment
      simp [substituteNatExpr, evalNatExpr, substTm, ih]
      rfl
  | add left right ihLeft ihRight =>
      funext environment
      simp [substituteNatExpr, evalNatExpr, substTm, ihLeft, ihRight]
      rfl

inductive NatTypeSyntax : Nat → Type where
  | natural {n : Nat} : NatTypeSyntax n
  | finite {n : Nat} : NatExpr n → NatTypeSyntax n
  deriving Repr

def substituteNatType {m n : Nat} (substitution : NatSubstitution m n) :
    NatTypeSyntax n → NatTypeSyntax m
  | .natural => .natural
  | .finite index => .finite (substituteNatExpr substitution index)

def interpretNatType {n : Nat} : NatTypeSyntax n → Ty (NatEnv n)
  | .natural => natTy
  | .finite index => finTy (evalNatExpr index)

/-- The indexed `Fin` family commutes with the proved term substitution. -/
theorem interpretNatType_substitution {m n : Nat}
    (substitution : NatSubstitution m n) (type : NatTypeSyntax n) :
    interpretNatType (substituteNatType substitution type) =
      substTy (interpretNatType type) (interpretNatSubstitution substitution) := by
  cases type with
  | natural => rfl
  | finite index =>
      funext environment
      change Fin (evalNatExpr (substituteNatExpr substitution index) environment) =
        Fin (evalNatExpr index (interpretNatSubstitution substitution environment))
      apply congrArg Fin
      exact congrFun (evalNatExpr_substitution substitution index) environment

def finIndexType : NatTypeSyntax 1 :=
  .finite (.var ⟨0, by decide⟩)

def replaceIndexByThree : NatSubstitution 0 1 :=
  fun _ => .literal 3

/-- A concrete dependent substitution changes `Fin index` into `Fin 3`. -/
theorem substitute_fin_index_by_three :
    interpretNatType (substituteNatType replaceIndexByThree finIndexType) =
      fun _ : NatEnv 0 => Fin 3 := rfl

/-! ### Intrinsically typed Nat-domain dependent functions

The dependent Pi fragment binds Nat values. Its codomain may be Nat, `Fin`
indexed by any scoped Nat expression, or another such Pi. Applications
substitute their argument into the codomain with a simultaneous substitution.
-/

inductive DepTypeSyntax : Nat → Type where
  | natural {n : Nat} : DepTypeSyntax n
  | finite {n : Nat} : NatExpr n → DepTypeSyntax n
  | piNat {n : Nat} : DepTypeSyntax (n + 1) → DepTypeSyntax n

def substituteDepType {m n : Nat} (σ : NatSubstitution m n) :
    DepTypeSyntax n → DepTypeSyntax m
  | .natural => .natural
  | .finite index => .finite (substituteNatExpr σ index)
  | .piNat body => .piNat (substituteDepType (liftNatSubstitution σ) body)

def instantiateNatSubstitution {n : Nat} (argument : NatExpr n) :
    NatSubstitution n (n + 1) :=
  fun index => Fin.cases argument (fun oldIndex => .var oldIndex) index

theorem instantiate_substitution_renaming {n : Nat} (argument : NatExpr n)
    (expression : NatExpr n) :
    substituteNatExpr (instantiateNatSubstitution argument)
      (renameNatExpr Fin.succ expression) = expression := by
  induction expression with
  | var index => simp [substituteNatExpr, instantiateNatSubstitution, renameNatExpr]
  | literal value => rfl
  | successor expression ih => simp [substituteNatExpr, renameNatExpr, ih]
  | add left right ihLeft ihRight =>
      simp [substituteNatExpr, renameNatExpr, ihLeft, ihRight]

theorem instantiate_lift_composition {m n : Nat} (σ : NatSubstitution m n)
    (argument : NatExpr n) :
    composeNatSubstitution
        (instantiateNatSubstitution (substituteNatExpr σ argument))
        (liftNatSubstitution σ) =
      composeNatSubstitution σ (instantiateNatSubstitution argument) := by
  funext index
  refine Fin.cases ?_ (fun oldIndex => ?_) index
  · rfl
  · simp [composeNatSubstitution, instantiateNatSubstitution,
      liftNatSubstitution, instantiate_substitution_renaming, substituteNatExpr]

theorem substituteDepType_composition {l m n : Nat}
    (type : DepTypeSyntax n) (τ : NatSubstitution l m)
    (σ : NatSubstitution m n) :
    substituteDepType τ (substituteDepType σ type) =
      substituteDepType (composeNatSubstitution τ σ) type := by
  induction type generalizing l m with
  | natural => rfl
  | finite index =>
      simp only [substituteDepType]
      exact congrArg DepTypeSyntax.finite
        (substituteNatExpr_composition τ σ index)
  | piNat body ih =>
      simp only [substituteDepType]
      rw [ih (l := l + 1) (m := m + 1)
        (liftNatSubstitution τ) (liftNatSubstitution σ)]
      rw [liftNatSubstitution_composition]

theorem application_type_substitution {m n : Nat}
    (σ : NatSubstitution m n) (argument : NatExpr n)
    (codomain : DepTypeSyntax (n + 1)) :
    substituteDepType σ
        (substituteDepType (instantiateNatSubstitution argument) codomain) =
      substituteDepType (instantiateNatSubstitution (substituteNatExpr σ argument))
        (substituteDepType (liftNatSubstitution σ) codomain) := by
  rw [substituteDepType_composition codomain σ (instantiateNatSubstitution argument)]
  rw [substituteDepType_composition codomain
    (instantiateNatSubstitution (substituteNatExpr σ argument))
    (liftNatSubstitution σ)]
  exact congrArg (fun substitution => substituteDepType substitution codomain)
    (instantiate_lift_composition σ argument).symm

def interpretDepTypeSyntax {n : Nat} : DepTypeSyntax n → Ty (NatEnv n)
  | .natural => natTy
  | .finite index => finTy (evalNatExpr index)
  | .piNat body =>
      piTy (A := natTy) (fun pair : Ext (NatEnv n) natTy => interpretDepTypeSyntax body
        (extendNatEnv pair.1 (show Nat from pair.2)))

theorem interpretInstantiationNatSubstitution {n : Nat}
    (argument : NatExpr n) (environment : NatEnv n) :
    interpretNatSubstitution (instantiateNatSubstitution argument) environment =
      extendNatEnv environment (evalNatExpr argument environment) := by
  funext index
  refine Fin.cases ?_ (fun oldIndex => ?_) index
  · rfl
  · rfl

theorem interpretDepTypeSyntax_substitution {m n : Nat}
    (type : DepTypeSyntax n) (σ : NatSubstitution m n) :
    interpretDepTypeSyntax (substituteDepType σ type) =
      substTy (interpretDepTypeSyntax type) (interpretNatSubstitution σ) := by
  induction type generalizing m with
  | natural =>
      funext environment
      change Nat = Nat
      rfl
  | finite index =>
      funext environment
      simp only [interpretDepTypeSyntax, substituteDepType, substTy, finTy]
      apply congrArg Fin
      exact congrFun (evalNatExpr_substitution σ index) environment
  | piNat body ih =>
      funext environment
      dsimp [interpretDepTypeSyntax, substituteDepType, piTy, substTy, natTy]
      have codomainEq :
          (fun argument : Nat =>
            interpretDepTypeSyntax (substituteDepType (liftNatSubstitution σ) body)
              (extendNatEnv environment argument)) =
          (fun argument : Nat =>
            interpretDepTypeSyntax body
              (extendNatEnv (interpretNatSubstitution σ environment) argument)) := by
        funext argument
        calc
          _ = interpretDepTypeSyntax body
              (interpretNatSubstitution (liftNatSubstitution σ)
                (extendNatEnv environment argument)) :=
            congrFun (ih (m := m + 1) (liftNatSubstitution σ))
              (extendNatEnv environment argument)
          _ = _ := by rw [interpretLiftedNatSubstitution]
      exact congrArg (fun codomain => (argument : Nat) → codomain argument) codomainEq

/-- Interpreting a syntactically instantiated codomain agrees with evaluating
the original codomain at the interpreted argument. -/
theorem interpretApplicationCodomain {n : Nat} (codomain : DepTypeSyntax (n + 1))
    (argument : NatExpr n) (environment : NatEnv n) :
    interpretDepTypeSyntax
        (substituteDepType (instantiateNatSubstitution argument) codomain)
        environment =
      interpretDepTypeSyntax codomain
        (extendNatEnv environment (evalNatExpr argument environment)) := by
  calc
    _ = interpretDepTypeSyntax codomain
        (interpretNatSubstitution (instantiateNatSubstitution argument) environment) := by
      simpa [substTy] using
        congrFun (interpretDepTypeSyntax_substitution codomain
          (instantiateNatSubstitution argument)) environment
    _ = _ := by rw [interpretInstantiationNatSubstitution]

inductive DepTermSyntax : (n : Nat) → DepTypeSyntax n → Type where
  | natural {n : Nat} : NatExpr n → DepTermSyntax n .natural
  | finiteZero {n : Nat} (index : NatExpr n)
      (positive : ∀ environment, 0 < (show Nat from evalNatExpr index environment)) :
      DepTermSyntax n (.finite index)
  | lamNat {n : Nat} (codomain : DepTypeSyntax (n + 1)) :
      DepTermSyntax (n + 1) codomain → DepTermSyntax n (.piNat codomain)
  | appNat {n : Nat} (codomain : DepTypeSyntax (n + 1)) :
      DepTermSyntax n (.piNat codomain) → (argument : NatExpr n) →
      DepTermSyntax n (substituteDepType (instantiateNatSubstitution argument) codomain)

def substituteDepTerm {m n : Nat} (σ : NatSubstitution m n)
    {type : DepTypeSyntax n} : DepTermSyntax n type →
      DepTermSyntax m (substituteDepType σ type)
  | .natural expression => .natural (substituteNatExpr σ expression)
  | .finiteZero index positive =>
      .finiteZero (substituteNatExpr σ index) (fun environment => by
        rw [evalNatExpr_substitution]
        exact positive (interpretNatSubstitution σ environment))
  | .lamNat codomain body =>
      .lamNat (substituteDepType (liftNatSubstitution σ) codomain)
        (substituteDepTerm (liftNatSubstitution σ) body)
  | .appNat codomain function argument =>
      Eq.mp (congrArg (DepTermSyntax m)
        (application_type_substitution σ argument codomain).symm)
        (DepTermSyntax.appNat (substituteDepType (liftNatSubstitution σ) codomain)
          (substituteDepTerm σ function) (substituteNatExpr σ argument))

def evaluateDepTermSyntax {n : Nat} {type : DepTypeSyntax n} :
    DepTermSyntax n type → Tm (NatEnv n) (interpretDepTypeSyntax type)
  | .natural expression => by
      change (environment : NatEnv n) → Nat
      exact evalNatExpr expression
  | .finiteZero index positive => by
      change (environment : NatEnv n) → Fin (show Nat from evalNatExpr index environment)
      exact fun environment => ⟨0, positive environment⟩
  | .lamNat codomain body => by
      change (environment : NatEnv n) → (value : Nat) →
        interpretDepTypeSyntax codomain (extendNatEnv environment value)
      exact fun environment value =>
        evaluateDepTermSyntax body (extendNatEnv environment value)
  | .appNat codomain function argument => by
      change (environment : NatEnv n) →
        interpretDepTypeSyntax
          (substituteDepType (instantiateNatSubstitution argument) codomain)
          environment
      intro environment
      exact Eq.mp (interpretApplicationCodomain codomain argument environment).symm
        (evaluateDepTermSyntax function environment (evalNatExpr argument environment))

/-- Evaluation commutes with transport across an equality of intrinsic term
types. This makes casts introduced by dependent substitution explicit at the
semantic boundary. -/
theorem evaluateDepTermSyntax_cast {n : Nat} {left right : DepTypeSyntax n}
    (h : left = right) (term : DepTermSyntax n left) :
    evaluateDepTermSyntax (Eq.mp (congrArg (DepTermSyntax n) h) term) =
      Eq.mp (congrArg (fun type => Tm (NatEnv n) (interpretDepTypeSyntax type)) h)
        (evaluateDepTermSyntax term) := by
  cases h
  rfl

/-! Generic equality transport tools used at the dependent function boundary. -/

theorem eqMp_trans {α β γ : Sort u} (h : α = β) (k : β = γ) (value : α) :
    Eq.mp (h.trans k) value = Eq.mp k (Eq.mp h value) := by
  cases h
  cases k
  rfl

theorem dependentFunctionCast_apply {ι : Sort u} {P Q : ι → Sort v}
    (h : P = Q) (function : (i : ι) → P i) (index : ι) :
    Eq.mp (congrArg (fun family => (i : ι) → family i) h) function index =
      Eq.mp (congrFun h index) (function index) := by
  cases h
  rfl

theorem dependentValue_naturality {ι : Sort u} {P : ι → Sort v}
    (value : (index : ι) → P index) {left right : ι} (h : left = right) :
    Eq.mp (congrArg P h) (value left) = value right := by
  cases h
  rfl

/-- Applying related dependent functions at related arguments is compatible
with pointwise equality of their result families. -/
theorem dependentApplicationCongruence {ι : Sort u} {P Q : ι → Sort v}
    (familyEq : ∀ index, P index = Q index)
    (left : (index : ι) → P index) (right : (index : ι) → Q index)
    (functionsAgree : ∀ index, Eq.mp (familyEq index) (left index) = right index)
    {leftIndex rightIndex : ι} (indexEq : leftIndex = rightIndex) :
    Eq.mp (congrArg Q indexEq)
        (Eq.mp (familyEq leftIndex) (left leftIndex)) = right rightIndex := by
  calc
    _ = Eq.mp (congrArg Q indexEq) (right leftIndex) :=
      congrArg (Eq.mp (congrArg Q indexEq)) (functionsAgree leftIndex)
    _ = right rightIndex := dependentValue_naturality right indexEq

theorem eqMp_proof_irrel {α β : Sort u} (h k : α = β) (value : α) :
    Eq.mp h value = Eq.mp k value := by
  have proofsEqual : h = k := Subsingleton.elim _ _
  cases proofsEqual
  rfl

/-- The value cast induced by a type equality is heterogeneously equal to the
original value. -/
theorem castHEq {α β : Sort u} (h : α = β) (value : α) :
    HEq (Eq.mp h value) value :=
  @eqRec_heq (Sort u) (fun type => type) α β h value

/-- A dependent section preserves heterogeneous equality of its indices. -/
theorem dependentValueEnvironmentHEq {ι : Sort u} {P : ι → Sort v}
    (value : (index : ι) → P index) {leftIndex rightIndex : ι}
    (indexEq : leftIndex = rightIndex) : HEq (value leftIndex) (value rightIndex) := by
  have valueTransport := dependentValue_naturality value indexEq
  exact HEq.trans (castHEq (congrArg P indexEq) (value leftIndex)).symm
    (heq_of_eq valueTransport)

/-- Construct heterogeneous equality of dependent functions from an explicit
pointwise equality of result families and a transported pointwise relation. -/
theorem dependentFunctionsHEqOfFamilyEq {ι : Sort u} {P Q : ι → Sort v}
    (familyEq : ∀ index, P index = Q index)
    (left : (index : ι) → P index) (right : (index : ι) → Q index)
    (functionsAgree : ∀ index, Eq.mp (familyEq index) (left index) = right index) :
    HEq left right := by
  let familyEquality : P = Q := funext familyEq
  have piEquality := congrArg (fun family => (index : ι) → family index) familyEquality
  have castFunctions : Eq.mp piEquality left = right := by
    funext index
    calc
      _ = Eq.mp (congrFun familyEquality index) (left index) :=
        dependentFunctionCast_apply familyEquality left index
      _ = Eq.mp (familyEq index) (left index) :=
        eqMp_proof_irrel (congrFun familyEquality index) (familyEq index) _
      _ = right index := functionsAgree index
  have castLeft : Eq.mp piEquality left ≍ left :=
    @eqRec_heq (Sort (imax u v)) (fun type => type)
      ((index : ι) → P index) ((index : ι) → Q index) piEquality left
  exact HEq.trans castLeft.symm (heq_of_eq castFunctions)

/-- Application respects explicit family and argument equalities in HEq. -/
theorem dependentApplicationHEqOfFamilyEq {ι : Sort u} {P Q : ι → Sort v}
    (familyEq : ∀ index, P index = Q index)
    (left : (index : ι) → P index) (right : (index : ι) → Q index)
    (functionsAgree : ∀ index, Eq.mp (familyEq index) (left index) = right index)
    {leftIndex rightIndex : ι} (indexEq : leftIndex = rightIndex) :
    HEq (left leftIndex) (right rightIndex) := by
  have canonical := dependentApplicationCongruence
    familyEq left right functionsAgree indexEq
  have familyCast := @eqRec_heq (Sort v) (fun type => type)
    (P leftIndex) (Q leftIndex) (familyEq leftIndex) (left leftIndex)
  have argumentCast := @eqRec_heq (Sort v) (fun type => type)
    (Q leftIndex) (Q rightIndex) (congrArg Q indexEq)
    (Eq.mp (familyEq leftIndex) (left leftIndex))
  exact HEq.trans (HEq.trans familyCast.symm argumentCast.symm) (heq_of_eq canonical)

theorem finZero_transport {left right : Nat} (h : left = right)
    (leftPositive : 0 < left) (rightPositive : 0 < right) :
    Eq.mp (congrArg Fin h) (⟨0, leftPositive⟩ : Fin left) =
      (⟨0, rightPositive⟩ : Fin right) := by
  cases h
  rfl

theorem evaluateFiniteZero_substitution {m n : Nat}
    (σ : NatSubstitution m n) (index : NatExpr n)
    (positive : ∀ environment, 0 < (show Nat from evalNatExpr index environment))
    (environment : NatEnv m) :
    Eq.mp (congrFun (interpretDepTypeSyntax_substitution
        (.finite index) σ) environment)
      (evaluateDepTermSyntax
        (substituteDepTerm σ (.finiteZero index positive)) environment) =
      ⟨0, positive (interpretNatSubstitution σ environment)⟩ := by
  have hindex := congrFun (evalNatExpr_substitution σ index) environment
  have leftPositive :
      0 < (show Nat from evalNatExpr (substituteNatExpr σ index) environment) := by
    rw [hindex]
    exact positive (interpretNatSubstitution σ environment)
  change Eq.mp (congrArg Fin hindex) (⟨0, leftPositive⟩ : Fin _) = _
  exact finZero_transport hindex leftPositive
    (positive (interpretNatSubstitution σ environment))

theorem interpretDepType_lifted_substitution {m n : Nat}
    (σ : NatSubstitution m n) (codomain : DepTypeSyntax (n + 1))
    (environment : NatEnv m) :
    (fun value : Nat =>
      interpretDepTypeSyntax (substituteDepType (liftNatSubstitution σ) codomain)
        (extendNatEnv environment value)) =
    (fun value : Nat =>
      interpretDepTypeSyntax codomain
        (extendNatEnv (interpretNatSubstitution σ environment) value)) := by
  funext value
  calc
    _ = interpretDepTypeSyntax codomain
        (interpretNatSubstitution (liftNatSubstitution σ)
          (extendNatEnv environment value)) := by
      simpa [substTy] using
        congrFun (interpretDepTypeSyntax_substitution codomain
          (liftNatSubstitution σ)) (extendNatEnv environment value)
    _ = _ := by rw [interpretLiftedNatSubstitution]

/-- Semantic substitution preservation for the complete intrinsic Nat/Fin/Pi
fragment. The invariant is heterogeneous equality of evaluated values; the
lambda and application cases receive explicit Pi-family equalities. -/
theorem evaluateDepTermSyntax_substitution_heq {n : Nat} {type : DepTypeSyntax n}
    (term : DepTermSyntax n type) :
    ∀ {m : Nat} (σ : NatSubstitution m n) (environment : NatEnv m),
      HEq (evaluateDepTermSyntax (substituteDepTerm σ term) environment)
        (evaluateDepTermSyntax term (interpretNatSubstitution σ environment)) := by
  induction term with
  | natural expression =>
      intro m σ environment
      change HEq (evalNatExpr (substituteNatExpr σ expression) environment)
        (evalNatExpr expression (interpretNatSubstitution σ environment))
      exact heq_of_eq (congrFun (evalNatExpr_substitution σ expression) environment)
  | finiteZero index positive =>
      intro m σ environment
      have hIndex := congrFun (evalNatExpr_substitution σ index) environment
      have hLeftPositive :
          0 < (show Nat from evalNatExpr (substituteNatExpr σ index) environment) := by
        rw [hIndex]
        exact positive (interpretNatSubstitution σ environment)
      have hRightPositive :
          0 < (show Nat from evalNatExpr index (interpretNatSubstitution σ environment)) :=
        positive (interpretNatSubstitution σ environment)
      have hZero := finZero_transport hIndex hLeftPositive hRightPositive
      change HEq (⟨0, hLeftPositive⟩ : Fin _) (⟨0, hRightPositive⟩ : Fin _)
      have hCast := castHEq (congrArg Fin hIndex) (⟨0, hLeftPositive⟩ : Fin _)
      exact HEq.trans hCast.symm (heq_of_eq hZero)
  | lamNat codomain body ih =>
      intro m σ environment
      let familyEq := interpretDepType_lifted_substitution σ codomain environment
      change HEq
        (fun value => evaluateDepTermSyntax
          (substituteDepTerm (liftNatSubstitution σ) body)
          (extendNatEnv environment value))
        (fun value => evaluateDepTermSyntax body
          (extendNatEnv (interpretNatSubstitution σ environment) value))
      apply dependentFunctionsHEqOfFamilyEq (fun value => congrFun familyEq value)
      intro value
      have ihValue := ih (liftNatSubstitution σ) (extendNatEnv environment value)
      have hEnvironment := interpretLiftedNatSubstitution σ environment value
      have bodyRelated := HEq.trans ihValue
        (dependentValueEnvironmentHEq (fun env => evaluateDepTermSyntax body env)
          hEnvironment)
      exact eq_of_heq (HEq.trans
        (castHEq (congrFun familyEq value)
          (evaluateDepTermSyntax (substituteDepTerm (liftNatSubstitution σ) body)
            (extendNatEnv environment value))) bodyRelated)
  | appNat codomain function argument ihFunction =>
      intro m σ environment
      let environmentS := interpretNatSubstitution σ environment
      let argumentD := evalNatExpr (substituteNatExpr σ argument) environment
      let argumentS := evalNatExpr argument environmentS
      have hArgument : argumentD = argumentS := by
        dsimp [argumentD, argumentS, environmentS]
        simpa [substTm] using congrFun (evalNatExpr_substitution σ argument) environment
      let familyEq := interpretDepType_lifted_substitution σ codomain environment
      have hFunctionHEq := ihFunction σ environment
      let functionD := evaluateDepTermSyntax (substituteDepTerm σ function) environment
      let functionS := evaluateDepTermSyntax function environmentS
      let piFamilyEq := congrArg (fun family => (value : Nat) → family value) familyEq
      have hFunctionEq : Eq.mp piFamilyEq functionD = functionS := by
        have castFunction := castHEq piFamilyEq functionD
        exact eq_of_heq (HEq.trans castFunction hFunctionHEq)
      have hFunctionPointwise (value : Nat) :
          Eq.mp (congrFun familyEq value) (functionD value) = functionS value := by
        calc
          _ = Eq.mp piFamilyEq functionD value :=
            (dependentFunctionCast_apply familyEq functionD value).symm
          _ = _ := congrFun hFunctionEq value
      have hRawApplication := dependentApplicationHEqOfFamilyEq
        (fun value => congrFun familyEq value) functionD functionS hFunctionPointwise hArgument

      let syntaxEq := (application_type_substitution σ argument codomain).symm
      let substitutedApplication := DepTermSyntax.appNat
        (substituteDepType (liftNatSubstitution σ) codomain)
        (substituteDepTerm σ function) (substituteNatExpr σ argument)
      have hSyntaxFamily := congrArg interpretDepTypeSyntax syntaxEq
      have hSyntaxEnvironment := congrFun hSyntaxFamily environment
      have hSubCodomain := interpretApplicationCodomain
        (substituteDepType (liftNatSubstitution σ) codomain)
        (substituteNatExpr σ argument) environment
      have hExpectedCodomain := interpretApplicationCodomain codomain argument environmentS
      have hTermTypeCast := congrArg
        (fun type => Tm (NatEnv m) (interpretDepTypeSyntax type)) syntaxEq
      have hFunctionTypeCast := congrArg
        (fun family => Tm (NatEnv m) family) hSyntaxFamily
      have hCastAtEnvironment :
          (Eq.mp hTermTypeCast (evaluateDepTermSyntax substitutedApplication) environment) =
            Eq.mp hSyntaxEnvironment (evaluateDepTermSyntax substitutedApplication environment) := by
        calc
          _ = (Eq.mp hFunctionTypeCast
              (evaluateDepTermSyntax substitutedApplication)) environment :=
            congrArg (fun value => value environment)
              (eqMp_proof_irrel hTermTypeCast hFunctionTypeCast _)
          _ = _ := dependentFunctionCast_apply hSyntaxFamily
            (evaluateDepTermSyntax substitutedApplication) environment
      have hSubstitutedApplicationEval :
          evaluateDepTermSyntax substitutedApplication environment =
            Eq.mp hSubCodomain.symm (functionD argumentD) := by
        rfl
      have hOriginalApplicationEval :
          evaluateDepTermSyntax (.appNat codomain function argument) environmentS =
            Eq.mp hExpectedCodomain.symm (functionS argumentS) := by
        rfl
      have hLeftEq :
          evaluateDepTermSyntax (substituteDepTerm σ (.appNat codomain function argument))
              environment =
            Eq.mp hSyntaxEnvironment (Eq.mp hSubCodomain.symm (functionD argumentD)) := by
        calc
          _ = (Eq.mp hTermTypeCast
              (evaluateDepTermSyntax substitutedApplication)) environment :=
            congrFun (evaluateDepTermSyntax_cast syntaxEq substitutedApplication) environment
          _ = _ := by rw [hCastAtEnvironment, hSubstitutedApplicationEval]
      have hRightEq :
          evaluateDepTermSyntax (.appNat codomain function argument) environmentS =
            Eq.mp hExpectedCodomain.symm (functionS argumentS) := hOriginalApplicationEval
      have hLeftTransport := castHEq hSyntaxEnvironment
        (Eq.mp hSubCodomain.symm (functionD argumentD))
      have hSubTransport := castHEq hSubCodomain.symm (functionD argumentD)
      have hRightTransport := castHEq hExpectedCodomain.symm (functionS argumentS)
      exact HEq.trans (HEq.trans (HEq.trans (heq_of_eq hLeftEq) hLeftTransport)
        (HEq.trans hSubTransport hRawApplication))
        (HEq.trans hRightTransport.symm (heq_of_eq hRightEq.symm))

/-- Homogeneous cast form of semantic substitution preservation, derived from
the heterogeneous induction invariant and the independently proved type
interpretation/substitution theorem. -/
theorem evaluateDepTermSyntax_substitution {m n : Nat}
    {type : DepTypeSyntax n} (σ : NatSubstitution m n)
    (term : DepTermSyntax n type) (environment : NatEnv m) :
    Eq.mp (congrFun (interpretDepTypeSyntax_substitution type σ) environment)
        (evaluateDepTermSyntax (substituteDepTerm σ term) environment) =
      evaluateDepTermSyntax term (interpretNatSubstitution σ environment) := by
  have typeEq := congrFun (interpretDepTypeSyntax_substitution type σ) environment
  have termHEq := evaluateDepTermSyntax_substitution_heq term σ environment
  exact eq_of_heq (HEq.trans (castHEq typeEq
    (evaluateDepTermSyntax (substituteDepTerm σ term) environment)) termHEq)

def dependentSuccessorFinFunction :
    DepTermSyntax 0 (.piNat (.finite (.successor (.var ⟨0, by decide⟩)))) :=
  .lamNat (.finite (.successor (.var ⟨0, by decide⟩)))
    (.finiteZero (.successor (.var ⟨0, by decide⟩))
      (fun environment => Nat.succ_pos (environment ⟨0, by decide⟩)))

def dependentSuccessorFinAtTwo : DepTermSyntax 0
    (substituteDepType
      (instantiateNatSubstitution (.literal 2))
      (.finite (.successor (.var ⟨0, by decide⟩)))) :=
  .appNat (.finite (.successor (.var ⟨0, by decide⟩)))
    dependentSuccessorFinFunction (.literal 2)

def natExpressionLambda {n : Nat} (expression : NatExpr (n + 1)) :
    DepTermSyntax n (.piNat .natural) :=
  .lamNat .natural (.natural expression)

/-- Substitution/evaluation commutes with a Nat lambda whose body is in the
supported Nat expression language. The new binder is preserved exactly by
`liftNatSubstitution`. -/
theorem evaluateNatExpressionLambda_substitution {m n : Nat}
    (σ : NatSubstitution m n) (expression : NatExpr (n + 1))
    (environment : NatEnv m) :
    evaluateDepTermSyntax (substituteDepTerm σ (natExpressionLambda expression)) environment =
      evaluateDepTermSyntax (natExpressionLambda expression)
        (interpretNatSubstitution σ environment) := by
  funext (value : Nat)
  change evalNatExpr
      (substituteNatExpr (liftNatSubstitution σ) expression)
      (extendNatEnv environment value) =
    evalNatExpr expression
      (extendNatEnv (interpretNatSubstitution σ environment) value)
  calc
    _ = evalNatExpr expression
        (interpretNatSubstitution (liftNatSubstitution σ)
          (extendNatEnv environment value)) :=
      congrFun (evalNatExpr_substitution (liftNatSubstitution σ) expression)
        (extendNatEnv environment value)
    _ = _ := by rw [interpretLiftedNatSubstitution]

theorem dependent_successor_fin_application_evaluates_to_zero :
    (evaluateDepTermSyntax dependentSuccessorFinAtTwo) (fun i => Fin.elim0 i) =
      (⟨0, by decide⟩ : Fin 3) := rfl

/-- A nested dependent function returning `Fin (inner + 1)`. -/
def nestedDependentFinFunction : DepTermSyntax 0
    (.piNat (.piNat (.finite (.successor (.var ⟨0, by decide⟩))))) :=
  .lamNat (.piNat (.finite (.successor (.var ⟨0, by decide⟩))))
    (.lamNat (.finite (.successor (.var ⟨0, by decide⟩)))
      (.finiteZero (.successor (.var ⟨0, by decide⟩))
        (fun environment => Nat.succ_pos (environment ⟨0, by decide⟩))))

def nestedDependentFinFunctionAtTwo : DepTermSyntax 0
    (substituteDepType (instantiateNatSubstitution (.literal 2))
      (.piNat (.finite (.successor (.var ⟨0, by decide⟩))))) :=
  .appNat (.piNat (.finite (.successor (.var ⟨0, by decide⟩))))
    nestedDependentFinFunction (.literal 2)

def nestedDependentFinAtTwoThenThree : DepTermSyntax 0
    (substituteDepType (instantiateNatSubstitution (.literal 3))
      (.finite (.successor (.var ⟨0, by decide⟩)))) :=
  .appNat (.finite (.successor (.var ⟨0, by decide⟩)))
    nestedDependentFinFunctionAtTwo (.literal 3)

theorem nested_dependent_application_evaluates_to_zero :
    (evaluateDepTermSyntax nestedDependentFinAtTwoThenThree)
        (fun i => Fin.elim0 i) = (⟨0, by decide⟩ : Fin 4) := rfl

/-- The general substitution theorem covers two nested dependent applications
and both intervening dependent codomains. -/
theorem nested_dependent_application_substitution {m : Nat}
    (σ : NatSubstitution m 0) (environment : NatEnv m) :
    Eq.mp (congrFun
        (interpretDepTypeSyntax_substitution
          (substituteDepType (instantiateNatSubstitution (.literal 3))
            (.finite (.successor (.var ⟨0, by decide⟩)))) σ) environment)
      (evaluateDepTermSyntax
        (substituteDepTerm σ nestedDependentFinAtTwoThenThree) environment) =
      evaluateDepTermSyntax nestedDependentFinAtTwoThenThree
        (interpretNatSubstitution σ environment) :=
  evaluateDepTermSyntax_substitution σ nestedDependentFinAtTwoThenThree environment

end Morph.DependentCore
