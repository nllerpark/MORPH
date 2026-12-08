import Std
import MorphRuntime

/-!
# MORPH Certified 2×2 Matrix Translation Validation (`MorphMatrixCert`)

Round 8 M3: the first **independently certified non-scalar semantic
fragment**.  This module provides a kernel-verified denotational model of
exact 2×2 matrix statements plus a decidable certificate validator and its
machine-checked soundness proof, mirroring the architecture of
`MorphCertValidator` (scalar fragment) but over matrices.

## Design discipline (identical to the scalar validator)

1. `Mx4` is an **independent 4-tuple model**, deliberately distinct from the
   target runtime type `Morph.Mat2`.  The entrywise operations `mxAdd`,
   `mxSub`, `mxMul`, `mxTranspose`, `mxTrace`, `mxDet` mirror the `Mat2`
   definitions exactly, so the bridge lemmas below are definitional (`rfl`).
2. `MatExpr` / `ScalExpr` / `MatProp` with `denoteMat` / `denoteScal` /
   `denoteMatProp` define an **independent compositional semantics** over
   any entry type `α` with `Add`/`Sub`/`Mul`.
3. `MatSemanticallyEquivalent` is defined **directly via semantic
   bi-implication** (`∀ ρ, denoteMatProp ρ src ↔ denoteMatProp ρ tgt`),
   NEVER in terms of validation.
4. `validateMatStmtCert` is a decidable Boolean checker over untrusted
   certificates emitted by the Python compiler.
5. `validateMatStmtCert_sound` proves in the kernel (zero `sorry`, zero
   custom axioms):
   `validateMatStmtCert src tgt cert = true → MatSemanticallyEquivalent src tgt`.

## Scope and honest limitations

- The fragment is **exact 2×2 matrices over a common entry type**.
  Matrix literals, dimensions other than 2, mixed entry types, and
  higher analytic structures are outside the fragment; the Python frontend
  must report them as unsupported rather than silently approximate them.
- The certificates emitted by the current pipeline are **structural mirrors**
  (the pipeline has no matrix normalization pass yet).  Their value is:
  (a) a kernel-checked deep denotational model of matrix syntax that the
  scalar fragment could not provide;
  (b) a regression guard binding every emitted target statement back to the
  source AST through the independent model — a mutated statement makes the
  `decide` obligation fail;
  (c) the bridge lemmas below, which certify that the independent model is
  faithful to the target type `Morph.Mat2` actually used by emitted proofs.
-/

namespace Morph.MatCert

/-! ## 1. Independent 4-tuple model (deliberately distinct from `Morph.Mat2`) -/

/-- Independent denotational model of an exact 2×2 matrix. -/
structure Mx4 (α : Type) where
  a11 : α
  a12 : α
  a21 : α
  a22 : α
  deriving Repr

/-- Entrywise addition; mirrors `Morph.Mat2.add` definitionally. -/
def mxAdd {α : Type} [Add α] (A B : Mx4 α) : Mx4 α :=
  ⟨A.a11 + B.a11, A.a12 + B.a12, A.a21 + B.a21, A.a22 + B.a22⟩

/-- Entrywise subtraction; mirrors `Morph.Mat2.sub` definitionally. -/
def mxSub {α : Type} [Sub α] (A B : Mx4 α) : Mx4 α :=
  ⟨A.a11 - B.a11, A.a12 - B.a12, A.a21 - B.a21, A.a22 - B.a22⟩

/-- Matrix multiplication; mirrors `Morph.Mat2.mul` definitionally. -/
def mxMul {α : Type} [Add α] [Mul α] (A B : Mx4 α) : Mx4 α :=
  ⟨A.a11 * B.a11 + A.a12 * B.a21,
   A.a11 * B.a12 + A.a12 * B.a22,
   A.a21 * B.a11 + A.a22 * B.a21,
   A.a21 * B.a12 + A.a22 * B.a22⟩

/-- Transpose; mirrors `Morph.Mat2.transpose` definitionally. -/
def mxTranspose {α : Type} (A : Mx4 α) : Mx4 α :=
  ⟨A.a11, A.a21, A.a12, A.a22⟩

/-- Trace; mirrors `Morph.Mat2.trace` definitionally. -/
def mxTrace {α : Type} [Add α] (A : Mx4 α) : α :=
  A.a11 + A.a22

/-- Determinant; mirrors `Morph.Mat2.det` definitionally. -/
def mxDet {α : Type} [Sub α] [Mul α] (A : Mx4 α) : α :=
  A.a11 * A.a22 - A.a12 * A.a21

/-! ## 2. Matrix proposition syntax (parametric in the entry type) -/

/-- Matrix-valued expressions: variables, entrywise operations, transpose.
    No literals in this fragment: matrix literals are an unsupported case
    reported explicitly by the frontend. -/
inductive MatExpr (α : Type) where
  | mvar : String → MatExpr α
  | madd : MatExpr α → MatExpr α → MatExpr α
  | msub : MatExpr α → MatExpr α → MatExpr α
  | mmul : MatExpr α → MatExpr α → MatExpr α
  | mtr  : MatExpr α → MatExpr α
  deriving Repr

/-- Scalar-valued expressions built from matrices: determinant, trace, and
    scalar addition/multiplication. -/
inductive ScalExpr (α : Type) where
  | sdet   : MatExpr α → ScalExpr α
  | strace : MatExpr α → ScalExpr α
  | sadd   : ScalExpr α → ScalExpr α → ScalExpr α
  | smul   : ScalExpr α → ScalExpr α → ScalExpr α
  deriving Repr

/-- Propositions of the certified matrix fragment: matrix equalities, scalar
    equalities, propositional structure, and matrix binders.  `impP` carries
    explicit assumptions folded into a statement; `forallMat` carries
    universally quantified matrix binders. -/
inductive MatProp (α : Type) where
  | meq       : MatExpr α → MatExpr α → MatProp α
  | seq       : ScalExpr α → ScalExpr α → MatProp α
  | notP      : MatProp α → MatProp α
  | andP      : MatProp α → MatProp α → MatProp α
  | orP       : MatProp α → MatProp α → MatProp α
  | impP      : MatProp α → MatProp α → MatProp α
  | iffP      : MatProp α → MatProp α → MatProp α
  | forallMat : String → MatProp α → MatProp α
  deriving Repr

/-! ## 3. Independent compositional denotation -/

/-- Environment assigning a model matrix to each variable name. -/
abbrev MatEnv (α : Type) := String → Mx4 α

def updateMatEnv {α : Type} (ρ : MatEnv α) (x : String) (v : Mx4 α) : MatEnv α :=
  fun y => if y = x then v else ρ y

/-- Independent compositional denotation of matrix expressions. -/
def denoteMat {α : Type} [Add α] [Sub α] [Mul α] (ρ : MatEnv α) : MatExpr α → Mx4 α
  | .mvar x => ρ x
  | .madd a b => mxAdd (denoteMat ρ a) (denoteMat ρ b)
  | .msub a b => mxSub (denoteMat ρ a) (denoteMat ρ b)
  | .mmul a b => mxMul (denoteMat ρ a) (denoteMat ρ b)
  | .mtr  a => mxTranspose (denoteMat ρ a)

/-- Independent compositional denotation of scalar expressions. -/
def denoteScal {α : Type} [Add α] [Sub α] [Mul α] (ρ : MatEnv α) : ScalExpr α → α
  | .sdet a => mxDet (denoteMat ρ a)
  | .strace a => mxTrace (denoteMat ρ a)
  | .sadd a b => denoteScal ρ a + denoteScal ρ b
  | .smul a b => denoteScal ρ a * denoteScal ρ b

/-- Independent compositional denotation of matrix propositions. -/
def denoteMatProp {α : Type} [Add α] [Sub α] [Mul α] (ρ : MatEnv α) : MatProp α → Prop
  | .meq a b => denoteMat ρ a = denoteMat ρ b
  | .seq a b => denoteScal ρ a = denoteScal ρ b
  | .notP p => ¬ denoteMatProp ρ p
  | .andP p q => denoteMatProp ρ p ∧ denoteMatProp ρ q
  | .orP p q => denoteMatProp ρ p ∨ denoteMatProp ρ q
  | .impP p q => denoteMatProp ρ p → denoteMatProp ρ q
  | .iffP p q => (denoteMatProp ρ p ↔ denoteMatProp ρ q)
  | .forallMat x body => ∀ v : Mx4 α, denoteMatProp (updateMatEnv ρ x v) body

/-! ## 4. Non-circular semantic equivalence definition -/

/-- Environment agreement across an explicit binder correspondence map.
    Every source variable `x` mapped to target variable `y` has equal
    denotation in `ρs` and `ρt`. -/
def MatEnvAgrees {α : Type} (bm : List (String × String)) (ρs ρt : MatEnv α) : Prop :=
  ∀ x y, bm.lookup x = some y → ρs x = ρt y

/-- Closed semantic equivalence: under ANY environment, source and target
    propositions have identical mathematical truth value.  Completely
    independent of certificate validation! -/
def MatSemanticallyEquivalent {α : Type} [Add α] [Sub α] [Mul α]
    (src tgt : MatProp α) : Prop :=
  ∀ ρ : MatEnv α, denoteMatProp ρ src ↔ denoteMatProp ρ tgt

/-! ## 5. Translation certificates (produced by the untrusted compiler) -/

/-- Certificate structure for matrix expressions.  Monomorphic (no entry-type
    parameter), mirroring the scalar `ExprCert`. -/
inductive MatExprCert where
  | mvar
  | madd (c1 c2 : MatExprCert)
  | msub (c1 c2 : MatExprCert)
  | mmul (c1 c2 : MatExprCert)
  | mtr  (c : MatExprCert)
  deriving Repr, DecidableEq

/-- Certificate structure for scalar expressions. -/
inductive ScalExprCert where
  | sdet (c : MatExprCert)
  | strace (c : MatExprCert)
  | sadd (c1 c2 : ScalExprCert)
  | smul (c1 c2 : ScalExprCert)
  deriving Repr, DecidableEq

/-- Certificate structure for matrix propositions. -/
inductive MatPropCert where
  | meq (cm1 cm2 : MatExprCert)
  | seq (cs1 cs2 : ScalExprCert)
  | notP (c : MatPropCert)
  | andP (c1 c2 : MatPropCert)
  | orP (c1 c2 : MatPropCert)
  | impP (c1 c2 : MatPropCert)
  | iffP (c1 c2 : MatPropCert)
  | forallMat (c : MatPropCert)
  deriving Repr, DecidableEq

/-- Top-level translation certificate for a closed matrix statement.
    Statements are closed (∀-folded), so no initial binder map is needed. -/
structure MatStmtCert where
  propCert : MatPropCert
  deriving Repr, DecidableEq

/-! ## 6. Executable certificate validator (`Bool`) -/

/-- Ensure adding `(xs, xt)` to binder map `bm` cannot capture any existing
    target binder: no active source variable `x' ≠ xs` may already map to
    `xt`! -/
def noBinderCapture (bm : List (String × String)) (xs xt : String) : Bool :=
  bm.all (fun entry => entry.1 == xs || entry.2 != xt)

/-- Decidable structural validator for matrix expressions.  Pure matching:
    no entry-type computation, so emitted obligations are `decide`-able. -/
def validateMatExprCert {α : Type} (bm : List (String × String)) :
    MatExpr α → MatExpr α → MatExprCert → Bool
  | .mvar xs, .mvar xt, .mvar =>
      match bm.lookup xs with
      | some yt => yt == xt
      | none => false
  | .madd s1 s2, .madd t1 t2, .madd c1 c2 =>
      validateMatExprCert bm s1 t1 c1 && validateMatExprCert bm s2 t2 c2
  | .msub s1 s2, .msub t1 t2, .msub c1 c2 =>
      validateMatExprCert bm s1 t1 c1 && validateMatExprCert bm s2 t2 c2
  | .mmul s1 s2, .mmul t1 t2, .mmul c1 c2 =>
      validateMatExprCert bm s1 t1 c1 && validateMatExprCert bm s2 t2 c2
  | .mtr s1, .mtr t1, .mtr c1 =>
      validateMatExprCert bm s1 t1 c1
  | _, _, _ => false

/-- Decidable structural validator for scalar expressions. -/
def validateScalExprCert {α : Type} (bm : List (String × String)) :
    ScalExpr α → ScalExpr α → ScalExprCert → Bool
  | .sdet s1, .sdet t1, .sdet c1 => validateMatExprCert bm s1 t1 c1
  | .strace s1, .strace t1, .strace c1 => validateMatExprCert bm s1 t1 c1
  | .sadd s1 s2, .sadd t1 t2, .sadd c1 c2 =>
      validateScalExprCert bm s1 t1 c1 && validateScalExprCert bm s2 t2 c2
  | .smul s1 s2, .smul t1 t2, .smul c1 c2 =>
      validateScalExprCert bm s1 t1 c1 && validateScalExprCert bm s2 t2 c2
  | _, _, _ => false

/-- Decidable structural validator for matrix propositions.  The `forallMat`
    case extends the binder correspondence and rejects capturing binders. -/
def validateMatPropCert {α : Type} (bm : List (String × String)) :
    MatProp α → MatProp α → MatPropCert → Bool
  | .meq s1 s2, .meq t1 t2, .meq c1 c2 =>
      validateMatExprCert bm s1 t1 c1 && validateMatExprCert bm s2 t2 c2
  | .seq s1 s2, .seq t1 t2, .seq c1 c2 =>
      validateScalExprCert bm s1 t1 c1 && validateScalExprCert bm s2 t2 c2
  | .notP s1, .notP t1, .notP c1 =>
      validateMatPropCert bm s1 t1 c1
  | .andP s1 s2, .andP t1 t2, .andP c1 c2 =>
      validateMatPropCert bm s1 t1 c1 && validateMatPropCert bm s2 t2 c2
  | .orP s1 s2, .orP t1 t2, .orP c1 c2 =>
      validateMatPropCert bm s1 t1 c1 && validateMatPropCert bm s2 t2 c2
  | .impP s1 s2, .impP t1 t2, .impP c1 c2 =>
      validateMatPropCert bm s1 t1 c1 && validateMatPropCert bm s2 t2 c2
  | .iffP s1 s2, .iffP t1 t2, .iffP c1 c2 =>
      validateMatPropCert bm s1 t1 c1 && validateMatPropCert bm s2 t2 c2
  | .forallMat xs sbody, .forallMat xt tbody, .forallMat bc =>
      noBinderCapture bm xs xt &&
      validateMatPropCert ((xs, xt) :: bm) sbody tbody bc
  | _, _, _ => false

/-- Top-level executable validator for closed matrix statements. -/
def validateMatStmtCert {α : Type} (src tgt : MatProp α) (cert : MatStmtCert) : Bool :=
  validateMatPropCert [] src tgt cert.propCert

/-! ## 7. Machine-checked soundness proofs (zero `sorry`, zero custom axioms) -/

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

/-- Extending the binder map by a non-capturing pair preserves environment
    agreement on the updated environments. -/
theorem matEnvAgrees_cons {α : Type} {bm : List (String × String)} {ρs ρt : MatEnv α}
    (hagree : MatEnvAgrees bm ρs ρt)
    (xs xt : String) (v : Mx4 α)
    (hnocap : noBinderCapture bm xs xt = true) :
    MatEnvAgrees ((xs, xt) :: bm) (updateMatEnv ρs xs v) (updateMatEnv ρt xt v) := by
  intro x y hlu
  simp only [List.lookup] at hlu
  cases hxxs : (x == xs) with
  | true =>
    simp [hxxs] at hlu
    have hx : x = xs := eq_of_beq hxxs
    subst hx; subst hlu
    simp [updateMatEnv]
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
    simp [updateMatEnv, hne_s, hne_t]
    exact hagree x y hlu

/-- Soundness of matrix-expression validation: an accepted certificate forces
    equal denotations in every pair of agreeing environments. -/
theorem validateMatExprCert_sound {α : Type} [Add α] [Sub α] [Mul α] :
    ∀ (se : MatExpr α) (te : MatExpr α) (c : MatExprCert)
      (bm : List (String × String)) (ρs ρt : MatEnv α),
      MatEnvAgrees bm ρs ρt →
      validateMatExprCert bm se te c = true →
      denoteMat ρs se = denoteMat ρt te := by
  intro se
  induction se with
  | mvar xs =>
    intro te c bm ρs ρt hagree h
    cases te <;> cases c <;> simp [validateMatExprCert] at h
    rename_i xt
    cases hlu : bm.lookup xs with
    | none => simp [hlu] at h
    | some yt =>
      simp [hlu] at h
      subst h
      exact hagree xs yt hlu
  | madd s1 s2 ih1 ih2 =>
    intro te c bm ρs ρt hagree h
    cases te <;> cases c <;> simp [validateMatExprCert] at h
    rename_i t1 t2 c1 c2
    obtain ⟨h1, h2⟩ := h
    simp [denoteMat, ih1 t1 c1 bm ρs ρt hagree h1, ih2 t2 c2 bm ρs ρt hagree h2]
  | msub s1 s2 ih1 ih2 =>
    intro te c bm ρs ρt hagree h
    cases te <;> cases c <;> simp [validateMatExprCert] at h
    rename_i t1 t2 c1 c2
    obtain ⟨h1, h2⟩ := h
    simp [denoteMat, ih1 t1 c1 bm ρs ρt hagree h1, ih2 t2 c2 bm ρs ρt hagree h2]
  | mmul s1 s2 ih1 ih2 =>
    intro te c bm ρs ρt hagree h
    cases te <;> cases c <;> simp [validateMatExprCert] at h
    rename_i t1 t2 c1 c2
    obtain ⟨h1, h2⟩ := h
    simp [denoteMat, ih1 t1 c1 bm ρs ρt hagree h1, ih2 t2 c2 bm ρs ρt hagree h2]
  | mtr s1 ih =>
    intro te c bm ρs ρt hagree h
    cases te <;> cases c <;> simp [validateMatExprCert] at h
    rename_i t1 c1
    simp [denoteMat, ih t1 c1 bm ρs ρt hagree h]

/-- Soundness of scalar-expression validation. -/
theorem validateScalExprCert_sound {α : Type} [Add α] [Sub α] [Mul α] :
    ∀ (se : ScalExpr α) (te : ScalExpr α) (c : ScalExprCert)
      (bm : List (String × String)) (ρs ρt : MatEnv α),
      MatEnvAgrees bm ρs ρt →
      validateScalExprCert bm se te c = true →
      denoteScal ρs se = denoteScal ρt te := by
  intro se
  induction se with
  | sdet s1 =>
    intro te c bm ρs ρt hagree h
    cases te <;> cases c <;> simp [validateScalExprCert] at h
    rename_i t1 c1
    have e1 := validateMatExprCert_sound s1 t1 c1 bm ρs ρt hagree h
    simp [denoteScal, e1]
  | strace s1 =>
    intro te c bm ρs ρt hagree h
    cases te <;> cases c <;> simp [validateScalExprCert] at h
    rename_i t1 c1
    have e1 := validateMatExprCert_sound s1 t1 c1 bm ρs ρt hagree h
    simp [denoteScal, e1]
  | sadd s1 s2 ih1 ih2 =>
    intro te c bm ρs ρt hagree h
    cases te <;> cases c <;> simp [validateScalExprCert] at h
    rename_i t1 t2 c1 c2
    obtain ⟨h1, h2⟩ := h
    simp [denoteScal, ih1 t1 c1 bm ρs ρt hagree h1, ih2 t2 c2 bm ρs ρt hagree h2]
  | smul s1 s2 ih1 ih2 =>
    intro te c bm ρs ρt hagree h
    cases te <;> cases c <;> simp [validateScalExprCert] at h
    rename_i t1 t2 c1 c2
    obtain ⟨h1, h2⟩ := h
    simp [denoteScal, ih1 t1 c1 bm ρs ρt hagree h1, ih2 t2 c2 bm ρs ρt hagree h2]

/-- Soundness of matrix-proposition validation.  The binder cases update the
    two environments separately and preserve agreement via
    `matEnvAgrees_cons`; the non-capture side condition of the certificate
    is exactly what makes the chain of binder renamings sound. -/
theorem validateMatPropCert_sound {α : Type} [Add α] [Sub α] [Mul α] :
    ∀ (sp : MatProp α) (tp : MatProp α) (c : MatPropCert)
      (bm : List (String × String)) (ρs ρt : MatEnv α),
      MatEnvAgrees bm ρs ρt →
      validateMatPropCert bm sp tp c = true →
      (denoteMatProp ρs sp ↔ denoteMatProp ρt tp) := by
  intro sp
  induction sp with
  | meq s1 s2 =>
    intro tp c bm ρs ρt hagree h
    cases tp <;> cases c <;> simp [validateMatPropCert] at h
    rename_i t1 t2 c1 c2
    obtain ⟨h1, h2⟩ := h
    have e1 := validateMatExprCert_sound s1 t1 c1 bm ρs ρt hagree h1
    have e2 := validateMatExprCert_sound s2 t2 c2 bm ρs ρt hagree h2
    simp [denoteMatProp, e1, e2]
  | seq s1 s2 =>
    intro tp c bm ρs ρt hagree h
    cases tp <;> cases c <;> simp [validateMatPropCert] at h
    rename_i t1 t2 c1 c2
    obtain ⟨h1, h2⟩ := h
    have e1 := validateScalExprCert_sound s1 t1 c1 bm ρs ρt hagree h1
    have e2 := validateScalExprCert_sound s2 t2 c2 bm ρs ρt hagree h2
    simp [denoteMatProp, e1, e2]
  | notP s1 ih =>
    intro tp c bm ρs ρt hagree h
    cases tp <;> cases c <;> simp [validateMatPropCert] at h
    rename_i t1 c1
    have hiff := ih t1 c1 bm ρs ρt hagree h
    simp [denoteMatProp, hiff]
  | andP s1 s2 ih1 ih2 =>
    intro tp c bm ρs ρt hagree h
    cases tp <;> cases c <;> simp [validateMatPropCert] at h
    rename_i t1 t2 c1 c2
    obtain ⟨h1, h2⟩ := h
    simp [denoteMatProp, ih1 t1 c1 bm ρs ρt hagree h1, ih2 t2 c2 bm ρs ρt hagree h2]
  | orP s1 s2 ih1 ih2 =>
    intro tp c bm ρs ρt hagree h
    cases tp <;> cases c <;> simp [validateMatPropCert] at h
    rename_i t1 t2 c1 c2
    obtain ⟨h1, h2⟩ := h
    simp [denoteMatProp, ih1 t1 c1 bm ρs ρt hagree h1, ih2 t2 c2 bm ρs ρt hagree h2]
  | impP s1 s2 ih1 ih2 =>
    intro tp c bm ρs ρt hagree h
    cases tp <;> cases c <;> simp [validateMatPropCert] at h
    rename_i t1 t2 c1 c2
    obtain ⟨h1, h2⟩ := h
    simp [denoteMatProp, ih1 t1 c1 bm ρs ρt hagree h1, ih2 t2 c2 bm ρs ρt hagree h2]
  | iffP s1 s2 ih1 ih2 =>
    intro tp c bm ρs ρt hagree h
    cases tp <;> cases c <;> simp [validateMatPropCert] at h
    rename_i t1 t2 c1 c2
    obtain ⟨h1, h2⟩ := h
    simp [denoteMatProp, ih1 t1 c1 bm ρs ρt hagree h1, ih2 t2 c2 bm ρs ρt hagree h2]
  | forallMat xs sbody ih =>
    intro tp c bm ρs ρt hagree h
    cases tp <;> cases c <;> simp [validateMatPropCert] at h
    rename_i xt tbody bc
    obtain ⟨hnocap, hbc⟩ := h
    simp only [denoteMatProp]
    constructor
    · intro hsrc v
      have hagree' := matEnvAgrees_cons hagree xs xt v hnocap
      exact (ih tbody bc ((xs, xt) :: bm) (updateMatEnv ρs xs v) (updateMatEnv ρt xt v) hagree' hbc).mp (hsrc v)
    · intro htgt v
      have hagree' := matEnvAgrees_cons hagree xs xt v hnocap
      exact (ih tbody bc ((xs, xt) :: bm) (updateMatEnv ρs xs v) (updateMatEnv ρt xt v) hagree' hbc).mpr (htgt v)

/-- **Main certified matrix translation validation theorem**: if the
    independent executable validator accepts `(src, tgt, cert)`, then `src`
    and `tgt` are mathematically equivalent under their independent
    compositional matrix semantics. -/
theorem validateMatStmtCert_sound {α : Type} [Add α] [Sub α] [Mul α]
    (src tgt : MatProp α) (cert : MatStmtCert)
    (h : validateMatStmtCert src tgt cert = true) :
    MatSemanticallyEquivalent src tgt := by
  intro ρ
  have hag : MatEnvAgrees [] ρ ρ := by
    intro x y hlu
    cases hlu
  exact validateMatPropCert_sound src tgt cert.propCert [] ρ ρ hag h

/-! ## 8. Faithful bridge to the target runtime type `Morph.Mat2` -/

/-- Convert a model matrix into the target runtime matrix. -/
def mat2OfMx4 {α : Type} (A : Mx4 α) : Morph.Mat2 α :=
  ⟨A.a11, A.a12, A.a21, A.a22⟩

/-- Convert a target runtime matrix into the model. -/
def mx4OfMat2 {α : Type} (A : Morph.Mat2 α) : Mx4 α :=
  ⟨A.a11, A.a12, A.a21, A.a22⟩

theorem mat2OfMx4_mxAdd {α : Type} [Add α] (A B : Mx4 α) :
    mat2OfMx4 (mxAdd A B) = mat2OfMx4 A + mat2OfMx4 B := rfl

theorem mat2OfMx4_mxSub {α : Type} [Sub α] (A B : Mx4 α) :
    mat2OfMx4 (mxSub A B) = mat2OfMx4 A - mat2OfMx4 B := rfl

theorem mat2OfMx4_mxMul {α : Type} [Add α] [Mul α] (A B : Mx4 α) :
    mat2OfMx4 (mxMul A B) = mat2OfMx4 A * mat2OfMx4 B := rfl

theorem mat2OfMx4_mxTranspose {α : Type} (A : Mx4 α) :
    mat2OfMx4 (mxTranspose A) = (mat2OfMx4 A).transpose := rfl

theorem mat2OfMx4_mxTrace {α : Type} [Add α] (A : Mx4 α) :
    mxTrace A = Morph.Mat2.trace (mat2OfMx4 A) := rfl

theorem mat2OfMx4_mxDet {α : Type} [Sub α] [Mul α] (A : Mx4 α) :
    mxDet A = Morph.Mat2.det (mat2OfMx4 A) := rfl

/-- Extensionality for target matrices: entrywise equality implies equality. -/
theorem mat2_ext {α : Type} {A B : Morph.Mat2 α}
    (h11 : A.a11 = B.a11) (h12 : A.a12 = B.a12)
    (h21 : A.a21 = B.a21) (h22 : A.a22 = B.a22) :
    A = B := by
  cases A; cases B; simp_all

/-- Evaluate a matrix expression directly in the target runtime type
    `Morph.Mat2` (the type actually used by emitted proofs). -/
def evalMat2 {α : Type} [Add α] [Sub α] [Mul α] :
    (String → Morph.Mat2 α) → MatExpr α → Morph.Mat2 α
  | env, .mvar x => env x
  | env, .madd a b => evalMat2 env a + evalMat2 env b
  | env, .msub a b => evalMat2 env a - evalMat2 env b
  | env, .mmul a b => evalMat2 env a * evalMat2 env b
  | env, .mtr a => (evalMat2 env a).transpose

/-- Evaluate a scalar expression directly in the target runtime type. -/
def evalScal2 {α : Type} [Add α] [Sub α] [Mul α] :
    (String → Morph.Mat2 α) → ScalExpr α → α
  | env, .sdet a => Morph.Mat2.det (evalMat2 env a)
  | env, .strace a => Morph.Mat2.trace (evalMat2 env a)
  | env, .sadd a b => evalScal2 env a + evalScal2 env b
  | env, .smul a b => evalScal2 env a * evalScal2 env b

/-- **Bridge theorem**: target-runtime evaluation coincides with the
    independent model denotation entrywise, for every environment. -/
theorem evalMat2_eq_denoteMat {α : Type} [Add α] [Sub α] [Mul α]
    (env : String → Morph.Mat2 α) (e : MatExpr α) :
    evalMat2 env e = mat2OfMx4 (denoteMat (fun y => mx4OfMat2 (env y)) e) := by
  induction e with
  | mvar x => rfl
  | madd a b ih_a ih_b =>
    simp only [evalMat2, denoteMat]
    rw [ih_a, ih_b]
    exact (mat2OfMx4_mxAdd _ _).symm
  | msub a b ih_a ih_b =>
    simp only [evalMat2, denoteMat]
    rw [ih_a, ih_b]
    exact (mat2OfMx4_mxSub _ _).symm
  | mmul a b ih_a ih_b =>
    simp only [evalMat2, denoteMat]
    rw [ih_a, ih_b]
    exact (mat2OfMx4_mxMul _ _).symm
  | mtr a ih_a =>
    simp only [evalMat2, denoteMat]
    rw [ih_a]
    exact (mat2OfMx4_mxTranspose _).symm

/-- Bridge theorem for scalar expressions. -/
theorem evalScal2_eq_denoteScal {α : Type} [Add α] [Sub α] [Mul α]
    (env : String → Morph.Mat2 α) (s : ScalExpr α) :
    evalScal2 env s = denoteScal (fun y => mx4OfMat2 (env y)) s := by
  induction s with
  | sdet a =>
    simp only [evalScal2, denoteScal]
    rw [evalMat2_eq_denoteMat]
    rfl
  | strace a =>
    simp only [evalScal2, denoteScal]
    rw [evalMat2_eq_denoteMat]
    rfl
  | sadd a b ih_a ih_b =>
    simp [evalScal2, denoteScal, ih_a, ih_b]
  | smul a b ih_a ih_b =>
    simp [evalScal2, denoteScal, ih_a, ih_b]

/-- Congruence corollary: model-level equality of denotations implies
    equality of target-runtime evaluations. -/
theorem evalMat2_eq_of_denote_eq {α : Type} [Add α] [Sub α] [Mul α]
    (env : String → Morph.Mat2 α) (e f : MatExpr α)
    (h : denoteMat (fun y => mx4OfMat2 (env y)) e =
         denoteMat (fun y => mx4OfMat2 (env y)) f) :
    evalMat2 env e = evalMat2 env f := by
  rw [evalMat2_eq_denoteMat, evalMat2_eq_denoteMat, h]

end Morph.MatCert
