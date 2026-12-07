import Std

/-!
# MORPH Certified Translation Validation (`MorphCertValidator`)

Implements a **non-circular, kernel-verified translation certificate validator**
for MORPH's supported mathematical fragment (`Int` / `Nat` / `Rat` arithmetic,
comparisons, logical connectives, quantifiers, scoped binders, and lossless
coercions).

Key architectural property:
- `SourceExpr` / `SourceProp` and `denoteSourceExpr` / `denoteSourceProp`
  define an **independent compositional semantics** of the source language.
- `TargetExpr` / `TargetProp` and `denoteTargetExpr` / `denoteTargetProp`
  define an **independent compositional semantics** of the lowered target IR / Lean form
  (canonical `le`/`lt` comparisons, explicit `add (neg _)` lowering, explicit coercions,
  alpha-renamed binders).
- `SemanticallyEquivalent` is defined directly via semantic bi-implication
  (`∀ ρ, denoteSourceProp ρ src ↔ denoteTargetProp ρ tgt`), NEVER in terms of validation.
- `validateStmtCert` is a decidable Boolean checker that validates an untrusted
  `StmtCert` emitted by the Python compiler.
- `validateStmtCert_sound` proves in Lean's kernel (zero `sorry`, zero custom axioms):
      `validateStmtCert src tgt cert = true → SemanticallyEquivalent src tgt`

Even if the Python compiler is untrusted, any accepted certificate produces a
kernel-verified proof of semantic equivalence between source and target.
-/

namespace Morph.Cert

/-! ## 1. Source Language Syntax & Independent Compositional Semantics -/

inductive SourceTy where
  | nat
  | int
  | rat
  deriving Repr, DecidableEq

inductive SourceExpr where
  | natLit : Nat → SourceExpr
  | intLit : Int → SourceExpr
  | ratLit : Rat → SourceExpr
  | var : String → SourceExpr
  | neg : SourceExpr → SourceExpr
  | add : SourceExpr → SourceExpr → SourceExpr
  | sub : SourceExpr → SourceExpr → SourceExpr
  | mul : SourceExpr → SourceExpr → SourceExpr
  | div : SourceExpr → SourceExpr → SourceExpr
  | sq  : SourceExpr → SourceExpr
  | coeNatInt : SourceExpr → SourceExpr
  | coeIntRat : SourceExpr → SourceExpr
  deriving Repr, DecidableEq

inductive SourceRel where
  | eq | ne | lt | le | gt | ge
  deriving Repr, DecidableEq

inductive SourceProp where
  | trueP
  | falseP
  | rel : SourceRel → SourceExpr → SourceExpr → SourceProp
  | notP : SourceProp → SourceProp
  | andP : SourceProp → SourceProp → SourceProp
  | orP : SourceProp → SourceProp → SourceProp
  | impP : SourceProp → SourceProp → SourceProp
  | iffP : SourceProp → SourceProp → SourceProp
  | forallP : String → SourceTy → SourceProp → SourceProp
  | existsP : String → SourceTy → SourceProp → SourceProp
  deriving Repr, DecidableEq

/-! ## 2. Target IR / Lowered Syntax (Deliberately Distinct Canonical Form) -/

inductive TargetTy where
  | nat
  | int
  | rat
  deriving Repr, DecidableEq

inductive TargetExpr where
  | ratVal : Rat → TargetExpr
  | var : String → TargetExpr
  | neg : TargetExpr → TargetExpr
  | add : TargetExpr → TargetExpr → TargetExpr
  | sub : TargetExpr → TargetExpr → TargetExpr
  | mul : TargetExpr → TargetExpr → TargetExpr
  | div : TargetExpr → TargetExpr → TargetExpr
  | pow2 : TargetExpr → TargetExpr
  deriving Repr, DecidableEq

inductive TargetRel where
  | eq | ne | lt | le
  deriving Repr, DecidableEq

inductive TargetProp where
  | trueP
  | falseP
  | rel : TargetRel → TargetExpr → TargetExpr → TargetProp
  | notP : TargetProp → TargetProp
  | andP : TargetProp → TargetProp → TargetProp
  | orP : TargetProp → TargetProp → TargetProp
  | impP : TargetProp → TargetProp → TargetProp
  | iffP : TargetProp → TargetProp → TargetProp
  | forallP : String → TargetTy → TargetProp → TargetProp
  | existsP : String → TargetTy → TargetProp → TargetProp
  deriving Repr, DecidableEq

/-! ## 3. Independent Denotational Semantics (Over Exact Rationals `Rat`) -/

/-- Exact value assignment mapping variable names to rational denotations. -/
abbrev ValEnv := String → Rat

def updateVal (ρ : ValEnv) (x : String) (v : Rat) : ValEnv :=
  fun y => if y = x then v else ρ y

/-- Domain predicate restricting a rational denotation to `Nat`, `Int`, or `Rat`. -/
def inSourceTy (ty : SourceTy) (v : Rat) : Prop :=
  match ty with
  | .nat => ∃ n : Nat, v = (n : Rat)
  | .int => ∃ k : Int, v = (k : Rat)
  | .rat => True

def inTargetTy (ty : TargetTy) (v : Rat) : Prop :=
  match ty with
  | .nat => ∃ n : Nat, v = (n : Rat)
  | .int => ∃ k : Int, v = (k : Rat)
  | .rat => True

/-- Independent compositional denotation of `SourceExpr`. -/
def denoteSourceExpr (ρ : ValEnv) : SourceExpr → Rat
  | .natLit n => (n : Rat)
  | .intLit k => (k : Rat)
  | .ratLit q => q
  | .var x => ρ x
  | .neg e => -(denoteSourceExpr ρ e)
  | .add a b => denoteSourceExpr ρ a + denoteSourceExpr ρ b
  | .sub a b => denoteSourceExpr ρ a - denoteSourceExpr ρ b
  | .mul a b => denoteSourceExpr ρ a * denoteSourceExpr ρ b
  | .div a b => denoteSourceExpr ρ a / denoteSourceExpr ρ b
  | .sq a => (denoteSourceExpr ρ a) * (denoteSourceExpr ρ a)
  | .coeNatInt e => denoteSourceExpr ρ e
  | .coeIntRat e => denoteSourceExpr ρ e

/-- Independent compositional denotation of `SourceProp`. -/
def denoteSourceProp (ρ : ValEnv) : SourceProp → Prop
  | .trueP => True
  | .falseP => False
  | .rel .eq a b => denoteSourceExpr ρ a = denoteSourceExpr ρ b
  | .rel .ne a b => denoteSourceExpr ρ a ≠ denoteSourceExpr ρ b
  | .rel .lt a b => denoteSourceExpr ρ a < denoteSourceExpr ρ b
  | .rel .le a b => denoteSourceExpr ρ a ≤ denoteSourceExpr ρ b
  | .rel .gt a b => denoteSourceExpr ρ b < denoteSourceExpr ρ a
  | .rel .ge a b => denoteSourceExpr ρ b ≤ denoteSourceExpr ρ a
  | .notP p => ¬ denoteSourceProp ρ p
  | .andP p q => denoteSourceProp ρ p ∧ denoteSourceProp ρ q
  | .orP p q => denoteSourceProp ρ p ∨ denoteSourceProp ρ q
  | .impP p q => denoteSourceProp ρ p → denoteSourceProp ρ q
  | .iffP p q => denoteSourceProp ρ p ↔ denoteSourceProp ρ q
  | .forallP x ty body => ∀ v : Rat, inSourceTy ty v → denoteSourceProp (updateVal ρ x v) body
  | .existsP x ty body => ∃ v : Rat, inSourceTy ty v ∧ denoteSourceProp (updateVal ρ x v) body

/-- Independent compositional denotation of `TargetExpr`. -/
def denoteTargetExpr (ρ : ValEnv) : TargetExpr → Rat
  | .ratVal q => q
  | .var x => ρ x
  | .neg e => -(denoteTargetExpr ρ e)
  | .add a b => denoteTargetExpr ρ a + denoteTargetExpr ρ b
  | .sub a b => denoteTargetExpr ρ a - denoteTargetExpr ρ b
  | .mul a b => denoteTargetExpr ρ a * denoteTargetExpr ρ b
  | .div a b => denoteTargetExpr ρ a / denoteTargetExpr ρ b
  | .pow2 a => (denoteTargetExpr ρ a) ^ 2

/-- Independent compositional denotation of `TargetProp`. -/
def denoteTargetProp (ρ : ValEnv) : TargetProp → Prop
  | .trueP => True
  | .falseP => False
  | .rel .eq a b => denoteTargetExpr ρ a = denoteTargetExpr ρ b
  | .rel .ne a b => denoteTargetExpr ρ a ≠ denoteTargetExpr ρ b
  | .rel .lt a b => denoteTargetExpr ρ a < denoteTargetExpr ρ b
  | .rel .le a b => denoteTargetExpr ρ a ≤ denoteTargetExpr ρ b
  | .notP p => ¬ denoteTargetProp ρ p
  | .andP p q => denoteTargetProp ρ p ∧ denoteTargetProp ρ q
  | .orP p q => denoteTargetProp ρ p ∨ denoteTargetProp ρ q
  | .impP p q => denoteTargetProp ρ p → denoteTargetProp ρ q
  | .iffP p q => denoteTargetProp ρ p ↔ denoteTargetProp ρ q
  | .forallP x ty body => ∀ v : Rat, inTargetTy ty v → denoteTargetProp (updateVal ρ x v) body
  | .existsP x ty body => ∃ v : Rat, inTargetTy ty v ∧ denoteTargetProp (updateVal ρ x v) body

/-! ## 4. Non-Circular Semantic Equivalence Definition -/

/-- Environment agreement across an explicit binder correspondence map `bm : List (String × String)`.
    Every source variable `x` mapped to target variable `y` has equal denotation in `ρs` and `ρt`. -/
def EnvAgrees (bm : List (String × String)) (ρs ρt : ValEnv) : Prop :=
  ∀ x y, bm.lookup x = some y → ρs x = ρt y

/-- Closed semantic equivalence: under ANY environment `ρ`, source and target propositions
    have identical mathematical truth value. Completely independent of certificate validation! -/
def SemanticallyEquivalent (src : SourceProp) (tgt : TargetProp) : Prop :=
  ∀ ρ : ValEnv, denoteSourceProp ρ src ↔ denoteTargetProp ρ tgt

/-! ## 5. Translation Certificates (Produced by Untrusted Compiler) -/

inductive TyCert where
  | natToNat
  | intToInt
  | ratToRat
  deriving Repr, DecidableEq

inductive ExprCert where
  | natLit
  | intLit
  | ratLit
  | var
  | neg (c : ExprCert)
  | add (c1 c2 : ExprCert)
  | sub (c1 c2 : ExprCert)
  | subAsAddNeg (c1 c2 : ExprCert)
  | mul (c1 c2 : ExprCert)
  | div (c1 c2 : ExprCert)
  | sqToPow2 (c : ExprCert)
  | sqToMulSelf (c : ExprCert)
  | coeNatInt (c : ExprCert)
  | coeIntRat (c : ExprCert)
  deriving Repr, DecidableEq

inductive PropCert where
  | trueP
  | falseP
  | relDirect (c1 c2 : ExprCert)
  | relFlipGe (c1 c2 : ExprCert)  -- source `a >= b` lowered to target `b <= a`
  | relFlipGt (c1 c2 : ExprCert)  -- source `a > b` lowered to target `b < a`
  | relEqSymm (c1 c2 : ExprCert)  -- source `a = b` lowered to target `b = a`
  | notP (c : PropCert)
  | andP (c1 c2 : PropCert)
  | orP (c1 c2 : PropCert)
  | impP (c1 c2 : PropCert)
  | iffP (c1 c2 : PropCert)
  | forallP (tc : TyCert) (bodyCert : PropCert)
  | existsP (tc : TyCert) (bodyCert : PropCert)
  deriving Repr, DecidableEq

/-- Top-level translation certificate for a closed statement. -/
structure StmtCert where
  initialBinders : List (String × String)
  propCert : PropCert
  deriving Repr, DecidableEq

/-! ## 6. Executable Certificate Validator (`Bool`) -/

def validateTyCert (st : SourceTy) (tt : TargetTy) (c : TyCert) : Bool :=
  match st, tt, c with
  | .nat, .nat, .natToNat => true
  | .int, .int, .intToInt => true
  | .rat, .rat, .ratToRat => true
  | _, _, _ => false

/-- Ensure adding `(xs, xt)` to binder map `bm` cannot capture any existing target binder:
    no active source variable `x' ≠ xs` may already map to `xt`! -/
def noBinderCapture (bm : List (String × String)) (xs xt : String) : Bool :=
  bm.all (fun entry => entry.1 == xs || entry.2 != xt)

def validateExprCert (bm : List (String × String)) :
    SourceExpr → TargetExpr → ExprCert → Bool
  | .natLit n, .ratVal q, .natLit => decide ((n : Rat) = q)
  | .intLit k, .ratVal q, .intLit => decide ((k : Rat) = q)
  | .ratLit q1, .ratVal q2, .ratLit => decide (q1 = q2)
  | .var xs, .var xt, .var =>
      match bm.lookup xs with
      | some yt => yt == xt
      | none => false
  | .neg se, .neg te, .neg c => validateExprCert bm se te c
  | .add s1 s2, .add t1 t2, .add c1 c2 =>
      validateExprCert bm s1 t1 c1 && validateExprCert bm s2 t2 c2
  | .sub s1 s2, .sub t1 t2, .sub c1 c2 =>
      validateExprCert bm s1 t1 c1 && validateExprCert bm s2 t2 c2
  | .sub s1 s2, .add t1 (.neg t2), .subAsAddNeg c1 c2 =>
      validateExprCert bm s1 t1 c1 && validateExprCert bm s2 t2 c2
  | .mul s1 s2, .mul t1 t2, .mul c1 c2 =>
      validateExprCert bm s1 t1 c1 && validateExprCert bm s2 t2 c2
  | .div s1 s2, .div t1 t2, .div c1 c2 =>
      validateExprCert bm s1 t1 c1 && validateExprCert bm s2 t2 c2
  | .sq s1, .pow2 t1, .sqToPow2 c =>
      validateExprCert bm s1 t1 c
  | .sq s1, .mul t1 t2, .sqToMulSelf c =>
      validateExprCert bm s1 t1 c && validateExprCert bm s1 t2 c
  | .coeNatInt s1, te, .coeNatInt c =>
      validateExprCert bm s1 te c
  | .coeIntRat s1, te, .coeIntRat c =>
      validateExprCert bm s1 te c
  | _, _, _ => false

def relMatches : SourceRel → TargetRel → Bool
  | .eq, .eq => true
  | .ne, .ne => true
  | .lt, .lt => true
  | .le, .le => true
  | _, _ => false

def validatePropCert (bm : List (String × String)) :
    SourceProp → TargetProp → PropCert → Bool
  | .trueP, .trueP, .trueP => true
  | .falseP, .falseP, .falseP => true
  | .rel sr s1 s2, .rel tr t1 t2, .relDirect c1 c2 =>
      relMatches sr tr && validateExprCert bm s1 t1 c1 && validateExprCert bm s2 t2 c2
  | .rel .ge s1 s2, .rel .le t1 t2, .relFlipGe c1 c2 =>
      validateExprCert bm s1 t2 c1 && validateExprCert bm s2 t1 c2
  | .rel .gt s1 s2, .rel .lt t1 t2, .relFlipGt c1 c2 =>
      validateExprCert bm s1 t2 c1 && validateExprCert bm s2 t1 c2
  | .rel .eq s1 s2, .rel .eq t1 t2, .relEqSymm c1 c2 =>
      validateExprCert bm s1 t2 c1 && validateExprCert bm s2 t1 c2
  | .notP sp, .notP tp, .notP c => validatePropCert bm sp tp c
  | .andP s1 s2, .andP t1 t2, .andP c1 c2 =>
      validatePropCert bm s1 t1 c1 && validatePropCert bm s2 t2 c2
  | .orP s1 s2, .orP t1 t2, .orP c1 c2 =>
      validatePropCert bm s1 t1 c1 && validatePropCert bm s2 t2 c2
  | .impP s1 s2, .impP t1 t2, .impP c1 c2 =>
      validatePropCert bm s1 t1 c1 && validatePropCert bm s2 t2 c2
  | .iffP s1 s2, .iffP t1 t2, .iffP c1 c2 =>
      validatePropCert bm s1 t1 c1 && validatePropCert bm s2 t2 c2
  | .forallP xs st sbody, .forallP xt tt tbody, .forallP tc bc =>
      validateTyCert st tt tc &&
      noBinderCapture bm xs xt &&
      validatePropCert ((xs, xt) :: bm) sbody tbody bc
  | .existsP xs st sbody, .existsP xt tt tbody, .existsP tc bc =>
      validateTyCert st tt tc &&
      noBinderCapture bm xs xt &&
      validatePropCert ((xs, xt) :: bm) sbody tbody bc
  | _, _, _ => false

/-- Check that every initial binder maps a name to itself (for open free variables under shared `ρ`). -/
def isIdentityMap (bm : List (String × String)) : Bool :=
  bm.all (fun entry => entry.1 == entry.2)

/-- Top-level executable validator for closed or identity-mapped theorem statements. -/
def validateStmtCert (src : SourceProp) (tgt : TargetProp) (cert : StmtCert) : Bool :=
  isIdentityMap cert.initialBinders &&
  validatePropCert cert.initialBinders src tgt cert.propCert

/-! ## 7. Machine-Checked Soundness Proofs (Zero `sorry`, Zero Custom Axioms) -/

theorem validateTyCert_sound {st : SourceTy} {tt : TargetTy} {c : TyCert}
    (h : validateTyCert st tt c = true) (v : Rat) :
    inSourceTy st v ↔ inTargetTy tt v := by
  cases st <;> cases tt <;> cases c <;> simp [validateTyCert, inSourceTy, inTargetTy] at h ⊢

theorem lookup_mem_of_some {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (a, b) :: rest, k, v, h => by
    simp only [List.lookup] at h
    cases hka : (k == a) with
    | true =>
      simp [hka] at h
      have heq : k = a := eq_of_beq hka
      subst heq; subst h
      exact List.mem_cons_self
    | false =>
      simp [hka] at h
      exact List.mem_cons_of_mem _ (lookup_mem_of_some h)

theorem envAgrees_cons {bm : List (String × String)} {ρs ρt : ValEnv}
    (hagree : EnvAgrees bm ρs ρt)
    (xs xt : String) (v : Rat)
    (hnocap : noBinderCapture bm xs xt = true) :
    EnvAgrees ((xs, xt) :: bm) (updateVal ρs xs v) (updateVal ρt xt v) := by
  intro x y hlu
  simp only [List.lookup] at hlu
  cases hxxs : (x == xs) with
  | true =>
    simp [hxxs] at hlu
    have hx : x = xs := eq_of_beq hxxs
    subst hx; subst hlu
    simp [updateVal]
  | false =>
    simp [hxxs] at hlu
    have hne_s : x ≠ xs := ne_of_beq_false hxxs
    have hmem : (x, y) ∈ bm := lookup_mem_of_some hlu
    have hall := List.all_eq_true.mp hnocap (x, y) hmem
    simp [hxxs] at hall
    have hne_t : y ≠ xt := by
      intro hy
      subst hy
      simp at hall
    simp [updateVal, hne_s, hne_t]
    exact hagree x y hlu

theorem envAgrees_identity {bm : List (String × String)} (hid : isIdentityMap bm = true)
    (ρ : ValEnv) : EnvAgrees bm ρ ρ := by
  intro x y hlu
  have hmem : (x, y) ∈ bm := lookup_mem_of_some hlu
  have heq_b := List.all_eq_true.mp hid (x, y) hmem
  have heq : x = y := eq_of_beq heq_b
  rw [heq]

theorem validateExprCert_sound :
    ∀ (se : SourceExpr) (te : TargetExpr) (c : ExprCert)
      (bm : List (String × String)) (ρs ρt : ValEnv),
      EnvAgrees bm ρs ρt →
      validateExprCert bm se te c = true →
      denoteSourceExpr ρs se = denoteTargetExpr ρt te := by
  intro se
  induction se with
  | natLit n =>
    intro te c bm ρs ρt _ h
    cases te <;> cases c <;> simp [validateExprCert] at h
    simpa [denoteSourceExpr, denoteTargetExpr] using h
  | intLit k =>
    intro te c bm ρs ρt _ h
    cases te <;> cases c <;> simp [validateExprCert] at h
    simpa [denoteSourceExpr, denoteTargetExpr] using h
  | ratLit q =>
    intro te c bm ρs ρt _ h
    cases te <;> cases c <;> simp [validateExprCert] at h
    simpa [denoteSourceExpr, denoteTargetExpr] using h
  | var xs =>
    intro te c bm ρs ρt hagree h
    cases te <;> cases c <;> simp [validateExprCert] at h
    rename_i xt
    cases hlu : bm.lookup xs with
    | none => simp [hlu] at h
    | some yt =>
      simp [hlu] at h
      subst h
      exact hagree xs yt hlu
  | neg s1 ih =>
    intro te c bm ρs ρt hagree h
    cases te <;> cases c <;> simp [validateExprCert] at h
    rename_i t1 c1
    simp [denoteSourceExpr, denoteTargetExpr, ih t1 c1 bm ρs ρt hagree h]
  | add s1 s2 ih1 ih2 =>
    intro te c bm ρs ρt hagree h
    cases te <;> cases c <;> simp [validateExprCert] at h
    rename_i t1 t2 c1 c2
    obtain ⟨h1, h2⟩ := h
    simp [denoteSourceExpr, denoteTargetExpr, ih1 t1 c1 bm ρs ρt hagree h1, ih2 t2 c2 bm ρs ρt hagree h2]
  | sub s1 s2 ih1 ih2 =>
    intro te c bm ρs ρt hagree h
    cases te with
    | sub t1 t2 =>
      cases c <;> simp [validateExprCert] at h
      rename_i c1 c2
      obtain ⟨h1, h2⟩ := h
      simp [denoteSourceExpr, denoteTargetExpr, ih1 t1 c1 bm ρs ρt hagree h1, ih2 t2 c2 bm ρs ρt hagree h2]
    | add t1 t2 =>
      cases t2 with
      | neg t2' =>
        cases c <;> simp [validateExprCert] at h
        rename_i c1 c2
        obtain ⟨h1, h2⟩ := h
        have e1 := ih1 t1 c1 bm ρs ρt hagree h1
        have e2 := ih2 t2' c2 bm ρs ρt hagree h2
        simp only [denoteSourceExpr, denoteTargetExpr, e1, e2]
        grind
      | _ => cases c <;> simp [validateExprCert] at h
    | _ => cases c <;> simp [validateExprCert] at h
  | mul s1 s2 ih1 ih2 =>
    intro te c bm ρs ρt hagree h
    cases te <;> cases c <;> simp [validateExprCert] at h
    rename_i t1 t2 c1 c2
    obtain ⟨h1, h2⟩ := h
    simp [denoteSourceExpr, denoteTargetExpr, ih1 t1 c1 bm ρs ρt hagree h1, ih2 t2 c2 bm ρs ρt hagree h2]
  | div s1 s2 ih1 ih2 =>
    intro te c bm ρs ρt hagree h
    cases te <;> cases c <;> simp [validateExprCert] at h
    rename_i t1 t2 c1 c2
    obtain ⟨h1, h2⟩ := h
    simp [denoteSourceExpr, denoteTargetExpr, ih1 t1 c1 bm ρs ρt hagree h1, ih2 t2 c2 bm ρs ρt hagree h2]
  | sq s1 ih =>
    intro te c bm ρs ρt hagree h
    cases te with
    | pow2 t1 =>
      cases c <;> simp [validateExprCert] at h
      rename_i c1
      have e1 := ih t1 c1 bm ρs ρt hagree h
      simp only [denoteSourceExpr, denoteTargetExpr, e1]
      grind
    | mul t1 t2 =>
      cases c <;> simp [validateExprCert] at h
      rename_i c1
      obtain ⟨h1, h2⟩ := h
      have e1 := ih t1 c1 bm ρs ρt hagree h1
      have e2 := ih t2 c1 bm ρs ρt hagree h2
      simp only [denoteSourceExpr, denoteTargetExpr]
      rw [← e1, ← e2]
    | _ => cases c <;> simp [validateExprCert] at h
  | coeNatInt s1 ih =>
    intro te c bm ρs ρt hagree h
    cases c <;> simp [validateExprCert] at h
    rename_i c1
    exact ih te c1 bm ρs ρt hagree h
  | coeIntRat s1 ih =>
    intro te c bm ρs ρt hagree h
    cases c <;> simp [validateExprCert] at h
    rename_i c1
    exact ih te c1 bm ρs ρt hagree h

theorem validatePropCert_sound :
    ∀ (sp : SourceProp) (tp : TargetProp) (c : PropCert)
      (bm : List (String × String)) (ρs ρt : ValEnv),
      EnvAgrees bm ρs ρt →
      validatePropCert bm sp tp c = true →
      (denoteSourceProp ρs sp ↔ denoteTargetProp ρt tp) := by
  intro sp
  induction sp with
  | trueP =>
    intro tp c bm ρs ρt _ h
    cases tp <;> cases c <;> simp [validatePropCert] at h
    rfl
  | falseP =>
    intro tp c bm ρs ρt _ h
    cases tp <;> cases c <;> simp [validatePropCert] at h
    rfl
  | rel sr s1 s2 =>
    intro tp c bm ρs ρt hagree h
    cases tp with
    | rel tr t1 t2 =>
      cases c with
      | relDirect c1 c2 =>
        simp only [validatePropCert, Bool.and_eq_true] at h
        obtain ⟨⟨hrel, h1⟩, h2⟩ := h
        have e1 := validateExprCert_sound s1 t1 c1 bm ρs ρt hagree h1
        have e2 := validateExprCert_sound s2 t2 c2 bm ρs ρt hagree h2
        cases sr <;> cases tr <;> simp [relMatches] at hrel <;>
          simp [denoteSourceProp, denoteTargetProp, e1, e2]
      | relFlipGe c1 c2 =>
        cases sr <;> cases tr <;> simp [validatePropCert] at h
        obtain ⟨h1, h2⟩ := h
        have e1 := validateExprCert_sound s1 t2 c1 bm ρs ρt hagree h1
        have e2 := validateExprCert_sound s2 t1 c2 bm ρs ρt hagree h2
        simp [denoteSourceProp, denoteTargetProp, e1, e2]
      | relFlipGt c1 c2 =>
        cases sr <;> cases tr <;> simp [validatePropCert] at h
        obtain ⟨h1, h2⟩ := h
        have e1 := validateExprCert_sound s1 t2 c1 bm ρs ρt hagree h1
        have e2 := validateExprCert_sound s2 t1 c2 bm ρs ρt hagree h2
        simp [denoteSourceProp, denoteTargetProp, e1, e2]
      | relEqSymm c1 c2 =>
        cases sr <;> cases tr <;> simp [validatePropCert] at h
        obtain ⟨h1, h2⟩ := h
        have e1 := validateExprCert_sound s1 t2 c1 bm ρs ρt hagree h1
        have e2 := validateExprCert_sound s2 t1 c2 bm ρs ρt hagree h2
        simp [denoteSourceProp, denoteTargetProp, e1, e2, eq_comm]
      | _ => cases sr <;> cases tr <;> simp [validatePropCert] at h
    | _ => cases sr <;> cases c <;> simp [validatePropCert] at h
  | notP s1 ih =>
    intro tp c bm ρs ρt hagree h
    cases tp <;> cases c <;> simp [validatePropCert] at h
    rename_i t1 c1
    have hiff := ih t1 c1 bm ρs ρt hagree h
    simp [denoteSourceProp, denoteTargetProp, hiff]
  | andP s1 s2 ih1 ih2 =>
    intro tp c bm ρs ρt hagree h
    cases tp <;> cases c <;> simp [validatePropCert] at h
    rename_i t1 t2 c1 c2
    obtain ⟨h1, h2⟩ := h
    simp [denoteSourceProp, denoteTargetProp, ih1 t1 c1 bm ρs ρt hagree h1, ih2 t2 c2 bm ρs ρt hagree h2]
  | orP s1 s2 ih1 ih2 =>
    intro tp c bm ρs ρt hagree h
    cases tp <;> cases c <;> simp [validatePropCert] at h
    rename_i t1 t2 c1 c2
    obtain ⟨h1, h2⟩ := h
    simp [denoteSourceProp, denoteTargetProp, ih1 t1 c1 bm ρs ρt hagree h1, ih2 t2 c2 bm ρs ρt hagree h2]
  | impP s1 s2 ih1 ih2 =>
    intro tp c bm ρs ρt hagree h
    cases tp <;> cases c <;> simp [validatePropCert] at h
    rename_i t1 t2 c1 c2
    obtain ⟨h1, h2⟩ := h
    simp [denoteSourceProp, denoteTargetProp, ih1 t1 c1 bm ρs ρt hagree h1, ih2 t2 c2 bm ρs ρt hagree h2]
  | iffP s1 s2 ih1 ih2 =>
    intro tp c bm ρs ρt hagree h
    cases tp <;> cases c <;> simp [validatePropCert] at h
    rename_i t1 t2 c1 c2
    obtain ⟨h1, h2⟩ := h
    simp [denoteSourceProp, denoteTargetProp, ih1 t1 c1 bm ρs ρt hagree h1, ih2 t2 c2 bm ρs ρt hagree h2]
  | forallP xs st sbody ih =>
    intro tp c bm ρs ρt hagree h
    cases tp <;> cases c <;> simp [validatePropCert] at h
    rename_i xt tt tbody tc bc
    obtain ⟨⟨htc, hnocap⟩, hbc⟩ := h
    simp only [denoteSourceProp, denoteTargetProp]
    constructor
    · intro hsrc v hvt
      have hvs : inSourceTy st v := (validateTyCert_sound htc v).mpr hvt
      have hagree' := envAgrees_cons hagree xs xt v hnocap
      exact (ih tbody bc ((xs, xt) :: bm) (updateVal ρs xs v) (updateVal ρt xt v) hagree' hbc).mp (hsrc v hvs)
    · intro htgt v hvs
      have hvt : inTargetTy tt v := (validateTyCert_sound htc v).mp hvs
      have hagree' := envAgrees_cons hagree xs xt v hnocap
      exact (ih tbody bc ((xs, xt) :: bm) (updateVal ρs xs v) (updateVal ρt xt v) hagree' hbc).mpr (htgt v hvt)
  | existsP xs st sbody ih =>
    intro tp c bm ρs ρt hagree h
    cases tp <;> cases c <;> simp [validatePropCert] at h
    rename_i xt tt tbody tc bc
    obtain ⟨⟨htc, hnocap⟩, hbc⟩ := h
    simp only [denoteSourceProp, denoteTargetProp]
    constructor
    · rintro ⟨v, hvs, hs⟩
      have hvt : inTargetTy tt v := (validateTyCert_sound htc v).mp hvs
      have hagree' := envAgrees_cons hagree xs xt v hnocap
      exact ⟨v, hvt, (ih tbody bc ((xs, xt) :: bm) (updateVal ρs xs v) (updateVal ρt xt v) hagree' hbc).mp hs⟩
    · rintro ⟨v, hvt, ht⟩
      have hvs : inSourceTy st v := (validateTyCert_sound htc v).mpr hvt
      have hagree' := envAgrees_cons hagree xs xt v hnocap
      exact ⟨v, hvs, (ih tbody bc ((xs, xt) :: bm) (updateVal ρs xs v) (updateVal ρt xt v) hagree' hbc).mpr ht⟩

/-- **Main Certified Translation Validation Theorem**:
    If the independent executable validator accepts `(src, tgt, cert)`, then `src` and `tgt`
    are mathematically equivalent under their independent compositional semantics. -/
theorem validateStmtCert_sound
    (src : SourceProp) (tgt : TargetProp) (cert : StmtCert) :
    validateStmtCert src tgt cert = true →
    SemanticallyEquivalent src tgt := by
  intro h ρ
  simp only [validateStmtCert, Bool.and_eq_true] at h
  obtain ⟨hid, hprop⟩ := h
  have hagree := envAgrees_identity hid ρ
  exact validatePropCert_sound src tgt cert.propCert cert.initialBinders ρ ρ hagree hprop

end Morph.Cert
