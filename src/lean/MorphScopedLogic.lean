/-!
Handwritten bootstrap for implicational logic with a conservative truth
extension. A typing judgment is an inhabitant of `Term e Γ A`. Variables
carry both their scope and formula. Valuations range over Lean sorts.
-/

universe u

namespace Morph.ScopedLogic

inductive Formula where
  | atom : Nat → Formula
  | imp : Formula → Formula → Formula
  | truth : Formula
  deriving DecidableEq

inductive Var : List Formula → Formula → Type where
  | here : Var (A :: Γ) A
  | there : Var Γ A → Var (B :: Γ) A

inductive Term (extended : Bool) : List Formula → Formula → Type where
  | var : Var Γ A → Term extended Γ A
  | lam : Term extended (A :: Γ) B → Term extended Γ (.imp A B)
  | app : Term extended Γ (.imp A B) → Term extended Γ A → Term extended Γ B
  | truth : extended = true → Term extended Γ .truth

abbrev Ren (Γ Δ : List Formula) := {A : Formula} → Var Γ A → Var Δ A
abbrev Sub (extended : Bool) (Γ Δ : List Formula) :=
  {A : Formula} → Var Γ A → Term extended Δ A

def liftRen (ρ : Ren Γ Δ) : Ren (A :: Γ) (A :: Δ)
  | _, .here => .here
  | _, .there x => .there (ρ x)

def rename (ρ : Ren Γ Δ) : Term e Γ A → Term e Δ A
  | .var x => .var (ρ x)
  | .lam body => .lam (rename (liftRen ρ) body)
  | .app f a => .app (rename ρ f) (rename ρ a)
  | .truth gate => .truth gate

def liftSub (σ : Sub e Γ Δ) : Sub e (A :: Γ) (A :: Δ)
  | _, .here => .var .here
  | _, .there x => rename (fun y => .there y) (σ x)

def subst (σ : Sub e Γ Δ) : Term e Γ A → Term e Δ A
  | .var x => σ x
  | .lam body => .lam (subst (liftSub σ) body)
  | .app f a => .app (subst σ f) (subst σ a)
  | .truth gate => .truth gate

def denote (valuation : Nat → Sort u) : Formula → Sort u
  | .atom n => valuation n
  | .imp A B => denote valuation A → denote valuation B
  | .truth => PUnit

abbrev Env (valuation : Nat → Sort u) (Γ : List Formula) :=
  {A : Formula} → Var Γ A → denote valuation A

def extend (η : Env v Γ) (a : denote v A) : Env v (A :: Γ)
  | _, .here => a
  | _, .there x => η x

def compile (η : Env v Γ) : Term e Γ A → denote v A
  | .var x => η x
  | .lam body => fun a => compile (extend η a) body
  | .app f a => compile η f (compile η a)
  | .truth _ => PUnit.unit

def pullback (σ : Sub e Γ Δ) (η : Env v Δ) : Env v Γ :=
  fun x => compile η (σ x)

theorem compile_rename (ρ : Ren Γ Δ) (η : Env v Δ) (θ : Env v Γ)
    (agrees : ∀ {B} (x : Var Γ B), η (ρ x) = θ x) (t : Term e Γ A) :
    compile η (rename ρ t) = compile θ t := by
  induction t generalizing Δ with
  | var x => exact agrees x
  | lam body ih =>
    funext a
    apply ih (liftRen ρ) (extend η a) (extend θ a)
    intro B x
    cases x with
    | here => rfl
    | there x => exact agrees x
  | app f a ihf iha =>
    change compile η (rename ρ f) (compile η (rename ρ a)) = compile θ f (compile θ a)
    rw [ihf ρ η θ agrees, iha ρ η θ agrees]
  | truth => rfl

/-- Scope and type preservation are expressed by the result index of `subst`.
This theorem compares evaluations under pointwise-related environments. -/
theorem compile_subst_agrees (σ : Sub e Γ Δ) (η : Env v Δ) (θ : Env v Γ)
    (agrees : ∀ {B} (x : Var Γ B), compile η (σ x) = θ x) (t : Term e Γ A) :
    compile η (subst σ t) = compile θ t := by
  induction t generalizing Δ with
  | var x => exact agrees x
  | lam body ih =>
    funext a
    apply ih (liftSub σ) (extend η a) (extend θ a)
    intro B x
    cases x with
    | here => rfl
    | there x =>
      change compile (extend η a) (rename (fun y => .there y) (σ x)) = θ x
      exact (compile_rename (fun y => .there y) (extend η a) η
        (fun _ => rfl) (σ x)).trans (agrees x)
  | app f a ihf iha =>
    change compile η (subst σ f) (compile η (subst σ a)) = compile θ f (compile θ a)
    rw [ihf σ η θ agrees, iha σ η θ agrees]
  | truth => rfl

theorem compile_subst (σ : Sub e Γ Δ) (η : Env v Δ) (t : Term e Γ A) :
    compile η (subst σ t) = compile (pullback σ η) t :=
  compile_subst_agrees σ η (pullback σ η) (fun _ => rfl) t

theorem liftSub_here (σ : Sub e Γ Δ) :
    liftSub (A := A) σ (Var.here (Γ := Γ)) = Term.var Var.here := rfl

theorem liftSub_there (σ : Sub e Γ Δ) (x : Var Γ B) :
    liftSub (A := A) σ (.there x) = rename (fun y => .there y) (σ x) := rfl

/-- In the base language the designated truth formula has a closed proof. -/
def eraseTruth : Formula → Formula
  | .atom n => .atom n
  | .imp A B => .imp (eraseTruth A) (eraseTruth B)
  | .truth => .imp (.atom 0) (.atom 0)

def eraseVar : Var Γ A → Var (Γ.map eraseTruth) (eraseTruth A)
  | .here => .here
  | .there x => .there (eraseVar x)

def erase : Term e Γ A → Term false (Γ.map eraseTruth) (eraseTruth A)
  | .var x => .var (eraseVar x)
  | .lam body => .lam (erase body)
  | .app f a => .app (erase f) (erase a)
  | .truth _ => .lam (.var .here)

def embed : Term false Γ A → Term true Γ A
  | .var x => .var x
  | .lam body => .lam (embed body)
  | .app f a => .app (embed f) (embed a)
  | .truth h => nomatch h

inductive Base : Formula → Prop where
  | atom : Base (.atom n)
  | imp : Base A → Base B → Base (.imp A B)

theorem eraseTruth_base {A : Formula} (h : Base A) : eraseTruth A = A := by
  induction h with
  | atom => rfl
  | imp _ _ ihA ihB => simp [eraseTruth, ihA, ihB]

theorem eraseTruth_context {Γ : List Formula} (h : ∀ A ∈ Γ, Base A) :
    Γ.map eraseTruth = Γ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
    simp only [List.map_cons, eraseTruth_base (h A (List.mem_cons_self ..)),
      ih (fun B hB => h B (List.mem_cons_of_mem _ hB))]

/-- Derivability at base sequents is reflected by the truth extension. -/
def conservative (hΓ : ∀ B ∈ Γ, Base B) (hA : Base A) (t : Term true Γ A) :
    Term false Γ A :=
  eraseTruth_context hΓ ▸ eraseTruth_base hA ▸ erase t

theorem base_sequent_derivability_iff (hΓ : ∀ B ∈ Γ, Base B) (hA : Base A) :
    Nonempty (Term false Γ A) ↔ Nonempty (Term true Γ A) :=
  ⟨fun ⟨t⟩ => ⟨embed t⟩, fun ⟨t⟩ => ⟨conservative hΓ hA t⟩⟩

/-- The de Bruijn slots of all variable occurrences, including those under lambdas. -/
def Var.slot : Var Γ A → Nat
  | .here => 0
  | .there x => x.slot + 1

def variableTrace : Term e Γ A → List Nat
  | .var x => [x.slot]
  | .lam body => variableTrace body
  | .app f a => variableTrace f ++ variableTrace a
  | .truth _ => []

theorem embed_preserves_variable_trace : (t : Term false Γ A) →
    variableTrace (embed t) = variableTrace t
  | .var _ => rfl
  | .lam body => embed_preserves_variable_trace body
  | .app f a => by
      simp only [embed, variableTrace, embed_preserves_variable_trace f,
        embed_preserves_variable_trace a]
  | .truth h => nomatch h

/-- Equivalence of source derivations is pointwise equality of proof denotations. -/
def SemEquiv (l r : Term e Γ A) : Prop :=
  ∀ (v : Nat → Prop) (η : Env v Γ), compile η l = compile η r

theorem conservative_roundtrip (hΓ : ∀ B ∈ Γ, Base B) (hA : Base A)
    (t : Term false Γ A) : SemEquiv (conservative hΓ hA (embed t)) t :=
  fun _ _ => rfl

theorem extension_roundtrip (hΓ : ∀ B ∈ Γ, Base B) (hA : Base A)
    (t : Term true Γ A) : SemEquiv (embed (conservative hΓ hA t)) t :=
  fun _ _ => rfl

end Morph.ScopedLogic
