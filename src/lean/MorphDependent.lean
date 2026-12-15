/-!
# Dependent-binder semantics

This module defines a de Bruijn calculus for dependent functions and pairs,
with context morphisms, capture-avoiding substitution, typing judgments, and
an environment-based semantic model. Its `Kind` fragment has no term-indexed
type former, so it does not establish general dependent type preservation.

The module proves lifting and substitution identities, type uniqueness for
the stated judgments, semantic weakening, and semantic substitution
compatibility up to `ValEq`. The semantic relation is sound for its listed
generators; completeness with respect to all extensional semantic equality is
not proved. Pair formation also has explicit counterexamples to unrestricted
identity and family determinacy. These limitations describe the formal model;
they do not establish correspondence with the executable Python compiler.
-/

namespace Morph.Dependent

/-! ## 1. Dependent mathematical syntax -/

/-- Dependent mathematical syntax with de Bruijn indices. -/
inductive Tm : Type where
  | var    : Nat → Tm        -- de Bruijn index
  | base   : Nat → Tm        -- indexed base type
  | app    : Tm → Tm → Tm    -- application
  | lam    : Tm → Tm → Tm    -- λ (x : A). b
  | pi     : Tm → Tm → Tm    -- Π (x : A). B
  | sigma  : Tm → Tm → Tm    -- Σ (x : A). B
  | pair   : Tm → Tm → Tm    -- dependent pair ⟨a, b⟩
  | fst    : Tm → Tm         -- first projection
  | snd    : Tm → Tm         -- second projection (dependent)
  deriving Repr, DecidableEq

/-! ## 2. Contexts and lookup -/

/-- Contexts are prepend-oriented telescopes: `A :: Γ` extends `Γ` with a
newest variable of type `A` at index `0`; index `j` addresses the variable
whose type entry sits `j` positions before the head. -/
abbrev Ctx := List Tm

/-- Raise every free de Bruijn index by `n`, starting from indices `≥ d`.

Inside a binder crossed, the crossing binder occupies index `d` of the
body, so the body is processed from `d + 1`; this is what makes
`raiseFrom` correct under binders. -/
def raiseFrom : Nat → Nat → Tm → Tm
  | d, n, .var i    => .var (if i ≥ d then i + n else i)
  | d, n, .app f a  => .app (raiseFrom d n f) (raiseFrom d n a)
  | d, n, .lam B b  => .lam (raiseFrom d n B) (raiseFrom (d + 1) n b)
  | d, n, .pi A B   => .pi (raiseFrom d n A) (raiseFrom (d + 1) n B)
  | d, n, .sigma A B => .sigma (raiseFrom d n A) (raiseFrom (d + 1) n B)
  | d, n, .pair a b => .pair (raiseFrom d n a) (raiseFrom d n b)
  | d, n, .fst p    => .fst (raiseFrom d n p)
  | d, n, .snd p    => .snd (raiseFrom d n p)
  | _, _, .base m   => .base m

/-- Uniform raise: shift every free index by `n`. -/
def raise (n : Nat) : Tm → Tm := raiseFrom 0 n

/-- Context lookup: the type of the variable at index `j`, or `none`.

Every retrieved entry is raised by one binder level per cons crossed, so
retrieval is uniform under context extension. -/
def lookupCtx : Ctx → Nat → Option Tm
  | [], _ => none
  | A :: _, 0 => some (raise 1 A)
  | _ :: Γ, j + 1 => Option.map (raise 1) (lookupCtx Γ j)

/-! ## 3. Capture-avoiding cut substitution -/

/-- `substCut k u t`: substitute `u` for the free occurrences of the
variable at index `k`.

Indices below `k` are unchanged; indices above `k` are renumbered down by
one (the cut variable is removed).  Under each binder crossed, `u` is
raised by the number of binders crossed, so the substitution is
capture-avoiding by construction (de Bruijn). -/
def substCut : Nat → Tm → Tm → Tm
  | k, u, .var i =>
      if i = k then u else if i < k then .var i else .var (i - 1)
  | k, u, .app f a  => .app (substCut k u f) (substCut k u a)
  | k, u, .lam B b  => .lam (substCut k u B) (substCut (k + 1) (raise 1 u) b)
  | k, u, .pi A B   => .pi (substCut k u A) (substCut (k + 1) (raise 1 u) B)
  | k, u, .sigma A B => .sigma (substCut k u A) (substCut (k + 1) (raise 1 u) B)
  | k, u, .pair a b => .pair (substCut k u a) (substCut k u b)
  | k, u, .fst p    => .fst (substCut k u p)
  | k, u, .snd p    => .snd (substCut k u p)
  | _, _, .base m   => .base m

/-- Top-level cut: substitute `u` for the newest variable (index `0`). -/
def subst (u : Tm) : Tm → Tm := substCut 0 u

/-- Raw free de Bruijn indices of a term (indices are read in each
subterm's own scope; binder bodies are listed with their local indices). -/
def fvList : Tm → List Nat
  | .var i    => [i]
  | .base _   => []
  | .app f a  => fvList f ++ fvList a
  | .lam B b  => fvList B ++ fvList b
  | .pi A B   => fvList A ++ fvList B
  | .sigma A B => fvList A ++ fvList B
  | .pair a b => fvList a ++ fvList b
  | .fst p    => fvList p
  | .snd p    => fvList p

/-! ## 4. Judgments -/

/-- `Kind Γ A`: `A` is a mathematical type in context `Γ`.

Types are formed from indexed base types and dependent function/pair
formation only; variables are not types in this fragment. -/
inductive Kind : Ctx → Tm → Prop where
  | base (Γ : Ctx) (n : Nat) : Kind Γ (.base n)
  | pi {Γ : Ctx} {A B : Tm} :
      Kind Γ A → Kind (A :: Γ) B → Kind Γ (.pi A B)
  | sigma {Γ : Ctx} {A B : Tm} :
      Kind Γ A → Kind (A :: Γ) B → Kind Γ (.sigma A B)

/-- `Has Γ t A`: the mathematical object `t` has type `A` in context `Γ`.

Application and second projection are dependently typed through `subst`:
`f : Π (x : A). B`, `a : A` gives `f a : B[a]`, and
`p : Σ (x : A). B` gives `snd p : B[fst p]`. -/
inductive Has : Ctx → Tm → Tm → Prop where
  | var {Γ : Ctx} {j : Nat} {A : Tm} :
      lookupCtx Γ j = some A → Has Γ (.var j) A
  | app {Γ : Ctx} {f a A B : Tm} :
      Has Γ f (.pi A B) → Has Γ a A → Has Γ (.app f a) (subst a B)
  | lam {Γ : Ctx} {A b B : Tm} :
      Kind Γ A → Has (A :: Γ) b B → Kind (A :: Γ) B →
      Has Γ (.lam A b) (.pi A B)
  | pair {Γ : Ctx} {a b A B : Tm} :
      Has Γ a A → Has (A :: Γ) b B →
      Has Γ (.pair a b) (.sigma A B)
  | fst {Γ : Ctx} {p : Tm} {A B : Tm} :
      Has Γ p (.sigma A B) → Has Γ (.fst p) A
  | snd {Γ : Ctx} {p : Tm} {A B : Tm} :
      Has Γ p (.sigma A B) → Has Γ (.snd p) (subst (Tm.fst p) B)

/-! ## 5. Morphism infrastructure (definitions; soundness in ) -/

/-- Image of the variable at index `j` under a morphism list `σ`.

Out-of-range indices map to the default base type `base 0`, so `varImg` is
total; well-scoped morphisms never consult the default. -/
def varImg (σ : List Tm) (j : Nat) : Tm :=
  match σ[j]? with
  | some s => s
  | none => .base 0

/-- Extend a morphism `σ : Γ → Δ` across one binder: the new variable maps
to itself, and every existing entry is raised by one. -/
def extSubst (σ : List Tm) : List Tm :=
  .var 0 :: σ.map (raise 1)

/-- Apply a morphism `σ` to a term, lifting under binders with `extSubst`.

Structural on the term, hence total. -/
def substList : List Tm → Tm → Tm
  | σ, .var j    => varImg σ j
  | _, .base m   => .base m
  | σ, .app f a  => .app (substList σ f) (substList σ a)
  | σ, .lam B b  => .lam (substList σ B) (substList (extSubst σ) b)
  | σ, .pi A B   => .pi (substList σ A) (substList (extSubst σ) B)
  | σ, .sigma A B => .sigma (substList σ A) (substList (extSubst σ) B)
  | σ, .pair a b => .pair (substList σ a) (substList σ b)
  | σ, .fst p    => .fst (substList σ p)
  | σ, .snd p    => .snd (substList σ p)

/-- `Morph Γ Δ σ`: `σ` is an index-aligned context morphism from `Γ` to
`Δ`.  Every variable of `Γ` has an image in `Δ`, and that image inhabits
the `σ`-image of the variable's type. -/
def Morph (Γ Δ : Ctx) (σ : List Tm) : Prop :=
  σ.length = Γ.length ∧
    ∀ j < Γ.length,
      ∃ A, lookupCtx Γ j = some A ∧ Has Δ (varImg σ j) (substList σ A)

/-! ## 6. raiseFrom laws -/

theorem raiseFrom_zero_zero (d : Nat) (t : Tm) : raiseFrom d 0 t = t := by
  induction t generalizing d
  case var i => simp only [raiseFrom]; split <;> simp
  case base => rfl
  case app f a ihf iha => simp [raiseFrom, ihf, iha]
  case lam B b ihB ihb => simp [raiseFrom, ihB, ihb]
  case pi A B ihA ihB => simp [raiseFrom, ihA, ihB]
  case sigma A B ihA ihB => simp [raiseFrom, ihA, ihB]
  case pair a b iha ihb => simp [raiseFrom, iha, ihb]
  case fst p ihp => simp [raiseFrom, ihp]
  case snd p ihp => simp [raiseFrom, ihp]

theorem raiseFrom_compose (d n₁ n₂ : Nat) (t : Tm) :
    raiseFrom d (n₁ + n₂) t = raiseFrom d n₁ (raiseFrom d n₂ t) := by
  induction t generalizing d
  case var i =>
    simp only [raiseFrom]
    by_cases hid : d ≤ i
    · have hge : d ≤ i + n₂ := Nat.le_trans hid (Nat.le_add_right i n₂)
      have hassoc : i + (n₁ + n₂) = i + n₂ + n₁ := by omega
      simp [hid, hge, hassoc]
    · simp [hid]
  case base => rfl
  case app f a ihf iha => simp [raiseFrom, ihf, iha]
  case lam B b ihB ihb => simp [raiseFrom, ihB, ihb]
  case pi A B ihA ihB => simp [raiseFrom, ihA, ihB]
  case sigma A B ihA ihB => simp [raiseFrom, ihA, ihB]
  case pair a b iha ihb => simp [raiseFrom, iha, ihb]
  case fst p ihp => simp [raiseFrom, ihp]
  case snd p ihp => simp [raiseFrom, ihp]

theorem raise_zero (t : Tm) : raise 0 t = t := raiseFrom_zero_zero 0 t

/-! ### 6.1 Cross-threshold lifting -/

/-- Raising from `d` by `m`, then from `d + m` by `n`, is raising from `d`
by `m + n`.  The lifting action composes across adjacent thresholds: this
is the algebraic content of crossing `m` binders and then `n` more. -/
theorem raiseFrom_raiseFrom (d m n : Nat) (t : Tm) :
    raiseFrom (d + m) n (raiseFrom d m t) = raiseFrom d (m + n) t := by
  induction t generalizing d m n with
  | var i =>
    simp only [raiseFrom]
    by_cases hid : d ≤ i
    · have h1 : i + m ≥ d + m := by omega
      have h2 : i + m + n = i + (m + n) := by omega
      simp [hid, h1, h2]
    · have h1 : ¬(i ≥ d + m) := by omega
      simp [hid, h1]
  | base => rfl
  | app f a ihf iha => simp [raiseFrom, ihf, iha]
  | lam B b ihB ihb =>
    have hth : d + m + 1 = d + 1 + m := by omega
    simp only [raiseFrom]
    rw [ihB d m n, hth, ihb (d + 1) m n]
  | pi A B ihA ihB =>
    have hth : d + m + 1 = d + 1 + m := by omega
    simp only [raiseFrom]
    rw [ihA d m n, hth, ihB (d + 1) m n]
  | sigma A B ihA ihB =>
    have hth : d + m + 1 = d + 1 + m := by omega
    simp only [raiseFrom]
    rw [ihA d m n, hth, ihB (d + 1) m n]
  | pair a b iha ihb => simp [raiseFrom, iha, ihb]
  | fst p ihp => simp [raiseFrom, ihp]
  | snd p ihp => simp [raiseFrom, ihp]

/-- Cross-threshold law specialized to threshold `0`. -/
theorem raiseFrom_zero_raise (m n : Nat) (t : Tm) :
    raiseFrom m n (raise m t) = raise (m + n) t := by
  have h := raiseFrom_raiseFrom 0 m n t
  rw [Nat.zero_add] at h
  exact h

/-- Uniform raising composes one step at a time: raising by `m`, then by
`1`, equals raising by `m + 1`. -/
theorem raise_one_raise (m : Nat) (t : Tm) :
    raise 1 (raise m t) = raise (m + 1) t := by
  have h : raise (1 + m) t = raise 1 (raise m t) := raiseFrom_compose 0 1 m t
  have hcomm : (1 : Nat) + m = m + 1 := by omega
  rw [hcomm] at h
  exact h.symm

/-! ## 7. Lookup consistency -/

theorem lookupCtx_nil (j : Nat) : lookupCtx [] j = none := by
  simp [lookupCtx]

theorem lookupCtx_cons_zero (A : Tm) (Γ : Ctx) :
    lookupCtx (A :: Γ) 0 = some (raise 1 A) := by
  simp [lookupCtx]

theorem lookupCtx_cons_succ (A : Tm) (Γ : Ctx) (j : Nat) :
    lookupCtx (A :: Γ) (j + 1) = Option.map (raise 1) (lookupCtx Γ j) := by
  simp [lookupCtx]

/-! ## 8. Non-capture identity -/

/-- Cutting a variable above every free index is the identity.

Hypothesis: every raw free index of `t` is `< k`.  Then the cut neither
replaces nor renumbers anything in `t`. -/
theorem substCut_id_of_fv_below (k : Nat) (u t : Tm)
    (h : ∀ i ∈ fvList t, i < k) : substCut k u t = t := by
  induction t generalizing k u
  case var i =>
    have hi : i < k := h i (by simp [fvList])
    have hne : ¬(i = k) := Nat.ne_of_lt hi
    simp [substCut, hne, hi]
  case base => rfl
  case app f a ihf iha =>
    have hf : ∀ i ∈ fvList f, i < k :=
      fun i hi => h i (List.mem_append.mpr (Or.inl hi))
    have ha : ∀ i ∈ fvList a, i < k :=
      fun i hi => h i (List.mem_append.mpr (Or.inr hi))
    simp only [substCut]
    rw [ihf k u hf, iha k u ha]
  case lam B b ihB ihb =>
    have hB : ∀ i ∈ fvList B, i < k :=
      fun i hi => h i (by simp [fvList, hi])
    have hb : ∀ i ∈ fvList b, i < k + 1 :=
      fun i hi => Nat.lt_of_lt_of_le (h i (by simp [fvList, hi]))
        (Nat.le_add_right k 1)
    simp only [substCut]
    rw [ihB k u hB, ihb (k + 1) (raise 1 u) hb]
  case pi A B ihA ihB =>
    have hA : ∀ i ∈ fvList A, i < k :=
      fun i hi => h i (by simp [fvList, hi])
    have hB : ∀ i ∈ fvList B, i < k + 1 :=
      fun i hi => Nat.lt_of_lt_of_le (h i (by simp [fvList, hi]))
        (Nat.le_add_right k 1)
    simp only [substCut]
    rw [ihA k u hA, ihB (k + 1) (raise 1 u) hB]
  case sigma A B ihA ihB =>
    have hA : ∀ i ∈ fvList A, i < k :=
      fun i hi => h i (by simp [fvList, hi])
    have hB : ∀ i ∈ fvList B, i < k + 1 :=
      fun i hi => Nat.lt_of_lt_of_le (h i (by simp [fvList, hi]))
        (Nat.le_add_right k 1)
    simp only [substCut]
    rw [ihA k u hA, ihB (k + 1) (raise 1 u) hB]
  case pair a b iha ihb =>
    have ha : ∀ i ∈ fvList a, i < k :=
      fun i hi => h i (List.mem_append.mpr (Or.inl hi))
    have hb : ∀ i ∈ fvList b, i < k :=
      fun i hi => h i (List.mem_append.mpr (Or.inr hi))
    simp only [substCut]
    rw [iha k u ha, ihb k u hb]
  case fst p ihp =>
    have hp : ∀ i ∈ fvList p, i < k :=
      fun i hi => h i hi
    simp only [substCut]
    rw [ihp k u hp]
  case snd p ihp =>
    have hp : ∀ i ∈ fvList p, i < k :=
      fun i hi => h i hi
    simp only [substCut]
    rw [ihp k u hp]

/-- Every type admitted by the current `Kind` judgment is closed with respect
to term variables. The syntax has dependent binders, but no type former that
can mention a term variable (for example, there is no `Fin n` type rule).
This theorem marks the boundary of this calculus: its current typing rules do
not model genuinely input-dependent codomains. -/
theorem kind_fvList_eq_nil {Γ : Ctx} {A : Tm} (h : Kind Γ A) :
    fvList A = [] := by
  induction h with
  | base => rfl
  | pi _ _ ihA ihB => simp [fvList, ihA, ihB]
  | sigma _ _ ihA ihB => simp [fvList, ihA, ihB]

/-- Substitution into a currently well-formed type is a no-op, because
`Kind` admits only closed type expressions. This is a proved limitation, not
the dependent substitution theorem needed by the compiler. -/
theorem subst_kind_eq_self {Γ : Ctx} {A : Tm} (h : Kind Γ A) (u : Tm) :
    subst u A = A := by
  apply substCut_id_of_fv_below 0 u A
  rw [kind_fvList_eq_nil h]
  simp

/-- For a codomain family admitted by `Kind`, the substitution-shaped result
type of application is constant. `Has.app` itself does not require this
`Kind` premise, so this applies only to the validated type fragment. -/
theorem kinded_codomain_substitution_is_constant {Γ : Ctx} {A B a : Tm}
    (hB : Kind (A :: Γ) B) :
    subst a B = B :=
  subst_kind_eq_self hB a

/-- Without a well-formed-context premise, `Has` still admits an
input-dependent application through an arbitrary variable type. The two
applications below have distinct result indices. This counterexample shows
why the `Kind` closedness theorem alone cannot supply compiler type safety. -/
theorem unvalidated_context_allows_dependent_app :
    let Γ := [Tm.base 0, Tm.base 0, Tm.pi (Tm.base 0) (Tm.var 0)]
    Has Γ (Tm.app (Tm.var 2) (Tm.var 0)) (Tm.var 0) ∧
    Has Γ (Tm.app (Tm.var 2) (Tm.var 1)) (Tm.var 1) ∧
    Tm.var 0 ≠ Tm.var 1 := by
  dsimp
  have hf : Has [Tm.base 0, Tm.base 0, Tm.pi (Tm.base 0) (Tm.var 0)]
      (Tm.var 2) (Tm.pi (Tm.base 0) (Tm.var 0)) := by
    apply Has.var
    simp [lookupCtx, raise, raiseFrom]
  have hx : Has [Tm.base 0, Tm.base 0, Tm.pi (Tm.base 0) (Tm.var 0)]
      (Tm.var 0) (Tm.base 0) := by
    apply Has.var
    simp [lookupCtx, raise, raiseFrom]
  have hy : Has [Tm.base 0, Tm.base 0, Tm.pi (Tm.base 0) (Tm.var 0)]
      (Tm.var 1) (Tm.base 0) := by
    apply Has.var
    simp [lookupCtx, raise, raiseFrom]
  refine ⟨?_, ?_, ?_⟩
  · simpa [subst, substCut] using (Has.app hf hx)
  · simpa [subst, substCut] using (Has.app hf hy)
  · intro h
    cases h

/-! ## 9. Dependent type uniqueness (determinism of `Has`) -/

/-- **Dependent type uniqueness.**  If `t` has type `A` and also type `A'`
in the same context, then `A = A'`.

The `Has` judgment is deterministic: constructor discrimination forces the
second derivation to use the same rule, and the induction hypotheses
transfer uniqueness through the subderivations. -/
theorem has_type_unique {Γ : Ctx} {t : Tm} {A : Tm}
    (h : Has Γ t A) : ∀ (A' : Tm), Has Γ t A' → A = A' := by
  induction h with
  | var hv =>
    intro A' h'
    cases h' with
    | @var g j A₁ hv' =>
      exact Option.some.inj (hv.symm.trans hv')
  | @app g f a A B hf ha ihf iha =>
    intro A' h'
    cases h' with
    | @app g₁ f₁ a₁ A₁ B₁ hf' ha' =>
      have e := Tm.pi.inj (ihf (.pi A₁ B₁) hf')
      rcases e with ⟨_, hB⟩
      rw [hB]
  | @lam g A b B hK hb hK' ihb =>
    intro A' h'
    cases h' with
    | @lam g₁ A₁ b₁ B₁ k1 h2 k2 =>
      have e := ihb B₁ h2
      rw [e]
  | @pair g a b A B ha hb iha ihb =>
    intro A' h'
    cases h' with
    | @pair g₁ a₁ b₁ A₁ B₁ ha' hb' =>
      have e1 := iha A₁ ha'
      subst e1
      have e2 := ihb B₁ hb'
      rw [e2]
  | @fst g p A B hp ihp =>
    intro A' h'
    cases h' with
    | @fst _ _ _ _ hp' =>
      rcases Tm.sigma.inj (ihp _ hp') with ⟨hA, _⟩
      exact hA
  | @snd g p A B hp ihp =>
    intro A' h'
    cases h' with
    | @snd g₁ p₁ A₁ B₁ hp' =>
      have e := Tm.sigma.inj (ihp (.sigma A₁ B₁) hp')
      rcases e with ⟨_, hB⟩
      rw [hB]

/-! ## 10. Morphism consistency lemmas -/

theorem varImg_cons_zero (s : Tm) (σ : List Tm) :
    varImg (s :: σ) 0 = s := by
  simp [varImg]

theorem varImg_cons_succ (s : Tm) (σ : List Tm) (j : Nat) :
    varImg (s :: σ) (j + 1) = varImg σ j := by
  simp [varImg]

theorem extSubst_length (σ : List Tm) :
    (extSubst σ).length = σ.length + 1 := by
  simp [extSubst]

/-! ## 11. Iterated extension and lift–substitution commutation -/

/-- m-fold extension of a morphism across `m` binders:
`extSubstN 0 σ = σ` and `extSubstN (m+1) σ = extSubst (extSubstN m σ)`.
Below the first `m` entries the image is the identity variable; beyond
them, entries are `σ` uniformly raised by `m`. -/
def extSubstN : Nat → List Tm → List Tm
  | 0, σ => σ
  | m + 1, σ => extSubst (extSubstN m σ)

/-- `varImg` commutes with pointwise raising: mapping `raise 1` over a
morphism list and then taking images is the same as raising every image
by `1`. -/
theorem varImg_map_raise (τ : List Tm) (j : Nat) :
    varImg (τ.map (raise 1)) j = raise 1 (varImg τ j) := by
  induction τ generalizing j with
  | nil => simp [varImg, raise, raiseFrom]
  | cons s τ ih =>
    cases j with
    | zero => simp [varImg]
    | succ j =>
      have hL : varImg ((s :: τ).map (raise 1)) (j + 1)
          = varImg (τ.map (raise 1)) j :=
        varImg_cons_succ (raise 1 s) (τ.map (raise 1)) j
      have hR : raise 1 (varImg (s :: τ) (j + 1))
          = raise 1 (varImg τ j) :=
        congrArg (raise 1) (varImg_cons_succ s τ j)
      rw [hL, hR]
      exact ih j

/-- Image law for iterated extension: the variable at index `j < m` maps
to the identity variable `j` under `extSubstN m σ`; beyond the first `m`
entries, `varImg` is `σ`'s image uniformly raised by `m`. -/
theorem varImg_extSubstN (m : Nat) (σ : List Tm) (j : Nat) :
    varImg (extSubstN m σ) j =
      if j < m then .var j else raise m (varImg σ (j - m)) := by
  induction m generalizing σ j with
  | zero =>
    have hn : ¬(j < 0) := by omega
    have hsub : j - 0 = j := by omega
    simp [extSubstN, hn, hsub, raise_zero]
  | succ m ih =>
    cases j with
    | zero =>
      have hpos : 0 < m + 1 := by omega
      simp [extSubstN, extSubst, varImg, hpos]
    | succ j =>
      have h1 : varImg (extSubstN (m + 1) σ) (j + 1)
          = raise 1 (varImg (extSubstN m σ) j) := by
        have hcons : extSubstN (m + 1) σ
            = .var 0 :: (extSubstN m σ).map (raise 1) := by
          simp [extSubstN, extSubst]
        rw [hcons, varImg_cons_succ, varImg_map_raise]
      rw [h1, ih]
      by_cases hj : j < m
      · have hj' : j + 1 < m + 1 := by omega
        simp [hj, hj']
        have hzero : j ≥ 0 := by omega
        simp [raise, raiseFrom, hzero]
      · have hj' : ¬(j + 1 < m + 1) := by omega
        have hsub : j + 1 - (m + 1) = j - m := by omega
        simp [hj, hj', hsub]
        exact raise_one_raise m (varImg σ (j - m))

/-- **Lift–substitution commutation (main family).**  Applying the
`(m+1)`-fold extension of `σ` to the term lifted past `m` binders is the
same as lifting past `m` binders the result of applying the `m`-fold
extension of `σ`.  This is the binder-case commutation identity required
by substitution preservation for the dependent fragment. -/
theorem substList_raiseFrom_extSubstN (m : Nat) (σ : List Tm) (t : Tm) :
    substList (extSubstN (m + 1) σ) (raiseFrom m 1 t)
      = raiseFrom m 1 (substList (extSubstN m σ) t) := by
  induction t generalizing m σ with
  | var i =>
    by_cases him : m ≤ i
    · have hL : substList (extSubstN (m + 1) σ) (raiseFrom m 1 (Tm.var i))
          = raise (m + 1) (varImg σ (i - m)) := by
        have h1 : raiseFrom m 1 (Tm.var i) = Tm.var (i + 1) := by
          simp [raiseFrom, him]
        rw [h1]
        show varImg (extSubstN (m + 1) σ) (i + 1)
            = raise (m + 1) (varImg σ (i - m))
        rw [varImg_extSubstN]
        simp [show ¬(i + 1 < m + 1) from by omega,
          show (i + 1 - (m + 1) : Nat) = i - m from by omega]
      have hR : raiseFrom m 1 (substList (extSubstN m σ) (Tm.var i))
          = raise (m + 1) (varImg σ (i - m)) := by
        show raiseFrom m 1 (varImg (extSubstN m σ) i)
            = raise (m + 1) (varImg σ (i - m))
        rw [varImg_extSubstN]
        simp [show ¬(i < m) from by omega]
        exact raiseFrom_zero_raise m 1 (varImg σ (i - m))
      rw [hL, hR]
    · have hL : substList (extSubstN (m + 1) σ) (raiseFrom m 1 (Tm.var i))
          = Tm.var i := by
        have h1 : raiseFrom m 1 (Tm.var i) = Tm.var i := by
          simp [raiseFrom, show ¬(m ≤ i) from by omega]
        rw [h1]
        show varImg (extSubstN (m + 1) σ) i = Tm.var i
        rw [varImg_extSubstN]
        simp [show i < m + 1 from by omega]
      have hR : raiseFrom m 1 (substList (extSubstN m σ) (Tm.var i))
          = Tm.var i := by
        show raiseFrom m 1 (varImg (extSubstN m σ) i) = Tm.var i
        rw [varImg_extSubstN]
        simp [show i < m from by omega, raiseFrom,
          show ¬(i ≥ m) from by omega]
      rw [hL, hR]
  | base => rfl
  | app f a ihf iha => simp [substList, raiseFrom, ihf, iha]
  | lam B b ihB ihb =>
    have hdom : substList (extSubstN (m + 1) σ) (raiseFrom m 1 B)
        = raiseFrom m 1 (substList (extSubstN m σ) B) := ihB m σ
    have hbody : substList (extSubst (extSubstN (m + 1) σ))
        (raiseFrom (m + 1) 1 b)
        = raiseFrom (m + 1) 1 (substList (extSubst (extSubstN m σ)) b) :=
      ihb (m + 1) σ
    simp [substList, raiseFrom, hdom, hbody]
  | pi A B ihA ihB =>
    have hdom : substList (extSubstN (m + 1) σ) (raiseFrom m 1 A)
        = raiseFrom m 1 (substList (extSubstN m σ) A) := ihA m σ
    have hbody : substList (extSubst (extSubstN (m + 1) σ))
        (raiseFrom (m + 1) 1 B)
        = raiseFrom (m + 1) 1 (substList (extSubst (extSubstN m σ)) B) :=
      ihB (m + 1) σ
    simp [substList, raiseFrom, hdom, hbody]
  | sigma A B ihA ihB =>
    have hdom : substList (extSubstN (m + 1) σ) (raiseFrom m 1 A)
        = raiseFrom m 1 (substList (extSubstN m σ) A) := ihA m σ
    have hbody : substList (extSubst (extSubstN (m + 1) σ))
        (raiseFrom (m + 1) 1 B)
        = raiseFrom (m + 1) 1 (substList (extSubst (extSubstN m σ)) B) :=
      ihB (m + 1) σ
    simp [substList, raiseFrom, hdom, hbody]
  | pair a b iha ihb => simp [substList, raiseFrom, iha, ihb]
  | fst p ihp => simp [substList, raiseFrom, ihp]
  | snd p ihp => simp [substList, raiseFrom, ihp]


/-! ## 12. Semantic model

The semantic domain uses closures represented as environment/body pairs.
This positive representation is accepted by Lean's positivity checker and
supports the evaluation and substitution results below. -/

/-- Semantic values.  Binders are closures `(environment, body)`. -/
inductive Val where
  | base  : Nat → Val
  | app   : Val → Val → Val
  | lam   : List Val → Tm → Val
  | pi    : Val → List Val → Tm → Val
  | sigma : Val → List Val → Tm → Val
  | pair  : Val → Val → Val
  | fst   : Val → Val
  | snd   : Val → Val

/-- Semantic environments: de Bruijn index → value. -/
abbrev Env := List Val

/-- Evaluation in a semantic environment.  Out-of-range indices evaluate to
the default base value `base 0`; well-scoped terms never consult it. -/
def eval : Tm → Env → Val
  | .var j, ρ => match ρ[j]? with | some v => v | none => .base 0
  | .base n, _ => .base n
  | .app f a, ρ => .app (eval f ρ) (eval a ρ)
  | .lam _ b, ρ => .lam ρ b
  | .pi A B, ρ => .pi (eval A ρ) ρ B
  | .sigma A B, ρ => .sigma (eval A ρ) ρ B
  | .pair a b, ρ => .pair (eval a ρ) (eval b ρ)
  | .fst p, ρ => .fst (eval p ρ)
  | .snd p, ρ => .snd (eval p ρ)

/-- The environment obtained by evaluating a morphism `σ` pointwise in `ρ`. -/
def envOf (σ : List Tm) (ρ : Env) : Env := σ.map (fun s => eval s ρ)

/-- Binder-free (first-order) terms: no `lam`, `pi`, or `sigma`.  This is
exactly the fragment in which the semantic substitution lemma holds with
pair closures; the dependent binders are the obstruction (§12.4), resolved
up to typed extensional equivalence in §13. -/
inductive BinderFree : Tm → Prop where
  | var  : ∀ j, BinderFree (.var j)
  | base : ∀ n, BinderFree (.base n)
  | app  : ∀ {f a}, BinderFree f → BinderFree a → BinderFree (.app f a)
  | pair : ∀ {a b}, BinderFree a → BinderFree b → BinderFree (.pair a b)
  | fst  : ∀ {p}, BinderFree p → BinderFree (.fst p)
  | snd  : ∀ {p}, BinderFree p → BinderFree (.snd p)

/-- **Semantic substitution compatibility (first-order fragment).**  For a
binder-free term, applying the morphism `σ` and then evaluating is the same
as evaluating in the `σ`-image environment.  The binder cases are exactly
where this fails for pair closures (§12.4); the full dependent fragment is
resolved up to `ValEq` in §13. -/
theorem eval_substList_binderFree {σ : List Tm} {ρ : Env} {t : Tm}
    (h : BinderFree t) :
    eval (substList σ t) ρ = eval t (envOf σ ρ) := by
  induction h with
  | var j =>
    cases hxy : σ[j]? with
    | some s =>
      have h1 : substList σ (Tm.var j) = s := by simp [substList, varImg, hxy]
      have h2 : (envOf σ ρ)[j]? = some (eval s ρ) := by
        simp [envOf, hxy]
      simp [eval, h1, h2]
    | none =>
      have h1 : substList σ (Tm.var j) = Tm.base 0 := by
        simp [substList, varImg, hxy]
      have h2 : (envOf σ ρ)[j]? = none := by
        simp [envOf, hxy]
      simp [eval, h1, h2]
  | base n => rfl
  | @app f a hf ha ihf iha => simp [eval, substList, ihf, iha]
  | @pair a b ha hb iha ihb => simp [eval, substList, iha, ihb]
  | @fst p hp ihp => simp [eval, substList, ihp]
  | @snd p hp ihp => simp [eval, substList, ihp]

/-! ## 12.5 Syntactic raise–substitution commutation on the binder-free
fragment

The one-binder cut commutation of the honest-scope discussion,
restricted to the binder-free fragment: cutting index `0` commutes with
uniform lifting `raise 1` when the cut term is raised from threshold `1`.
The `raise_one_*` lemmas record that uniform lifting distributes over the
pair- and projection-headed constructors. -/

theorem raise_one_app (f a : Tm) :
    raise 1 (.app f a) = .app (raise 1 f) (raise 1 a) := by
  simp [raise, raiseFrom]

theorem raise_one_pair (a b : Tm) :
    raise 1 (.pair a b) = .pair (raise 1 a) (raise 1 b) := by
  simp [raise, raiseFrom]

theorem raise_one_fst (p : Tm) :
    raise 1 (.fst p) = .fst (raise 1 p) := by
  simp [raise, raiseFrom]

theorem raise_one_snd (p : Tm) :
    raise 1 (.snd p) = .snd (raise 1 p) := by
  simp [raise, raiseFrom]

theorem substRaiseComm_binderFree {u B : Tm} (h : BinderFree B) :
    substCut 0 (raise 1 u) (raiseFrom 1 1 B) = raise 1 (substCut 0 u B) := by
  induction h with
  | var j =>
    by_cases hj : j = 0
    · subst hj
      simp [substCut, raiseFrom, raise]
    · have hj1 : j ≥ 1 := by omega
      have hadd : j - 1 + 1 = j := by omega
      simp [substCut, raiseFrom, raise, show ¬(j = 0) from hj, hj1, hadd]
  | base n => rfl
  | @app f a hf ha ihf iha =>
    simp only [substCut, raiseFrom]
    rw [ihf, iha, raise_one_app]
  | @pair a b ha hb iha ihb =>
    simp only [substCut, raiseFrom]
    rw [iha, ihb, raise_one_pair]
  | @fst p hp ihp =>
    simp only [substCut, raiseFrom]
    rw [ihp, raise_one_fst]
  | @snd p hp ihp =>
    simp only [substCut, raiseFrom]
    rw [ihp, raise_one_snd]

/-! ## 13. Typed extensional equivalence and binder substitution

Pair closures retain their captured environments, so semantic substitution
is expressed with an extensional relation rather than strict equality. The
relation `ValEq` relates closures whose bodies agree under all argument
environments and supports the binder cases of the substitution theorem. -/

/-- **Typed extensional equivalence on semantic values.**  The equivalence
closure of the extensional generation: closures and dependent type formers
are related when their bodies agree pointwise under all argument
environments; the diagonal, symmetry, and transitivity are generators, the
structural constructors are congruences, and the three computational
generators `beta`, `fstPair`, and `sndPair` relate a suspended closure application to the evaluation of
its body in the extended environment, and a suspended projection to the
selected component of a pair.  Adding generators is monotone: every
derivation in the pre-existing relation remains a derivation.  Soundness
(every generator preserves the intended extensional semantics) is a
metatheoretic argument; completeness with respect to semantic extensional
equivalence is not established here. -/
inductive ValEq : Val → Val → Prop where
  | refl  (v : Val) : ValEq v v
  | symm  {x y : Val} (h : ValEq x y) : ValEq y x
  | trans {x y z : Val} (h₁ : ValEq x y) (h₂ : ValEq y z) : ValEq x z
  | base  {n : Nat} : ValEq (.base n) (.base n)
  | app   {f₁ f₂ a₁ a₂ : Val} :
      ValEq f₁ f₂ → ValEq a₁ a₂ → ValEq (.app f₁ a₁) (.app f₂ a₂)
  | lam   {ρ₁ b₁ ρ₂ b₂} :
      (∀ v, ValEq (eval b₁ (v :: ρ₁)) (eval b₂ (v :: ρ₂))) →
      ValEq (.lam ρ₁ b₁) (.lam ρ₂ b₂)
  | pi    {A₁ B₁ ρ₁ A₂ B₂ ρ₂} :
      ValEq A₁ A₂ →
      (∀ v, ValEq (eval B₁ (v :: ρ₁)) (eval B₂ (v :: ρ₂))) →
      ValEq (.pi A₁ ρ₁ B₁) (.pi A₂ ρ₂ B₂)
  | sigma {A₁ B₁ ρ₁ A₂ B₂ ρ₂} :
      ValEq A₁ A₂ →
      (∀ v, ValEq (eval B₁ (v :: ρ₁)) (eval B₂ (v :: ρ₂))) →
      ValEq (.sigma A₁ ρ₁ B₁) (.sigma A₂ ρ₂ B₂)
  | pair  {a₁ b₁ a₂ b₂} :
      ValEq a₁ a₂ → ValEq b₁ b₂ → ValEq (.pair a₁ b₁) (.pair a₂ b₂)
  | fst   {p₁ p₂} : ValEq p₁ p₂ → ValEq (.fst p₁) (.fst p₂)
  | snd   {p₁ p₂} : ValEq p₁ p₂ → ValEq (.snd p₁) (.snd p₂)
  | beta    {ρ : Env} {b : Tm} {v : Val} :
      ValEq (.app (.lam ρ b) v) (eval b (v :: ρ))
  | fstPair {a b : Val} : ValEq (.fst (.pair a b)) a
  | sndPair {a b : Val} : ValEq (.snd (.pair a b)) b

/-- Equality implies extensional equivalence. -/
theorem ValEq.of_eq {v w : Val} (h : v = w) : ValEq v w := by
  subst h; exact ValEq.refl _

/-- Pointwise entry equivalence for environments. -/
def EnvIdxEq (r₁ r₂ : Option Val) : Prop :=
  (r₁ = none ∧ r₂ = none) ∨
    ∃ v₁ v₂, r₁ = some v₁ ∧ r₂ = some v₂ ∧ ValEq v₁ v₂

/-- Pointwise environment equivalence: every index addresses equivalent
entries (both absent, or present and `ValEq`-related). -/
def EnvEq (ρ₁ ρ₂ : Env) : Prop := ∀ j : Nat, EnvIdxEq (ρ₁[j]?) (ρ₂[j]?)

/-- Deleting environment entry `d`: the environment action of crossing one
binder while raising free indices. -/
def delEnv (E : Env) (d : Nat) : Env := E.take d ++ E.drop (d + 1)

theorem getElem?_delEnv (E : Env) : ∀ (d i : Nat),
    (delEnv E d)[i]? = if i ≥ d then E[i + 1]? else E[i]? := by
  intro d
  induction E generalizing d with
  | nil =>
    intro i
    by_cases h : i ≥ d
    · simp [delEnv, h]
    · simp [delEnv, h]
  | cons a l ih =>
    cases d with
    | zero =>
      intro i
      have hge : i ≥ 0 := by omega
      simp [delEnv, hge]
    | succ d' =>
      intro i
      have hdel : delEnv (a :: l) (d' + 1) = a :: delEnv l d' := by
        simp [delEnv, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      rw [hdel]
      cases i with
      | zero => simp
      | succ i' =>
        rw [List.getElem?_cons_succ, ih]
        by_cases h : i' ≥ d'
        · have h2 : i' + 1 ≥ d' + 1 := by omega
          simp [h, h2, List.getElem?_cons_succ]
        · have h2 : ¬(i' + 1 ≥ d' + 1) := by omega
          simp [h, h2, List.getElem?_cons_succ]

/-- Deleting under a cons: crossing the head entry leaves the tail
environment with its head entry restored. -/
theorem delEnv_cons (w : Val) (E : Env) (d : Nat) :
    delEnv (w :: E) (d + 1) = w :: delEnv E d := by
  simp [delEnv, List.take_succ_cons, List.drop_succ_cons, List.cons_append]

/-- **Threshold lifting.**  Raising free indices from threshold `d` by one
commutes with evaluation up to extensional equivalence, where the deleted
environment `delEnv E d` re-indexes the environment accordingly. -/
theorem raiseFrom_eval (s : Tm) : ∀ (d : Nat) (E : Env),
    ValEq (eval (raiseFrom d 1 s) E) (eval s (delEnv E d)) := by
  induction s with
  | var i =>
    intro d E
    by_cases h : i ≥ d
    · have h1 : raiseFrom d 1 (Tm.var i) = Tm.var (i + 1) := by simp [raiseFrom, h]
      have h2 : (delEnv E d)[i]? = E[i + 1]? := by
        simp [getElem?_delEnv, h]
      simp [eval, h1, h2]
      exact ValEq.refl _
    · have h1 : raiseFrom d 1 (Tm.var i) = Tm.var i := by simp [raiseFrom, h]
      have h2 : (delEnv E d)[i]? = E[i]? := by
        simp [getElem?_delEnv, h]
      simp [eval, h1, h2]
      exact ValEq.refl _
  | base n => intro d E; exact ValEq.refl _
  | @app f a ihf iha => intro d E; exact ValEq.app (ihf d E) (iha d E)
  | @lam B b ihB ihb =>
    intro d E
    apply ValEq.lam
    intro w
    have h := ihb (d + 1) (w :: E)
    simpa [delEnv_cons] using h
  | @pi A B ihA ihB =>
    intro d E
    apply ValEq.pi (ihA d E)
    intro w
    have h := ihB (d + 1) (w :: E)
    simpa [delEnv_cons] using h
  | @sigma A B ihA ihB =>
    intro d E
    apply ValEq.sigma (ihA d E)
    intro w
    have h := ihB (d + 1) (w :: E)
    simpa [delEnv_cons] using h
  | @pair a b iha ihb => intro d E; exact ValEq.pair (iha d E) (ihb d E)
  | @fst p ihp => intro d E; exact ValEq.fst (ihp d E)
  | @snd p ihp => intro d E; exact ValEq.snd (ihp d E)

/-- Cons-preserving pointwise environment equivalence. -/
theorem cons_envEq (w : Val) {ρ₁ ρ₂ : Env} (h : EnvEq ρ₁ ρ₂) :
    EnvEq (w :: ρ₁) (w :: ρ₂) := by
  intro j
  cases j with
  | zero => exact Or.inr ⟨w, w, rfl, rfl, ValEq.refl w⟩
  | succ j => exact h j

/-- **Environment congruence.**  Evaluation respects pointwise environment
equivalence. -/
theorem eval_envEq (t : Tm) : ∀ (ρ₁ ρ₂ : Env),
    EnvEq ρ₁ ρ₂ → ValEq (eval t ρ₁) (eval t ρ₂) := by
  induction t with
  | var j =>
    intro ρ₁ ρ₂ h
    have hj := h j
    simp only [EnvIdxEq] at hj
    cases hj with
    | inl hnn =>
      have h1 : ρ₁[j]? = none := hnn.1
      have h2 : ρ₂[j]? = none := hnn.2
      simp [eval, h1, h2]
      exact ValEq.refl _
    | inr hex =>
      obtain ⟨v₁, v₂, h₁, h₂, hv⟩ := hex
      simp [eval, h₁, h₂, hv]
  | base n => intro ρ₁ ρ₂ _; exact ValEq.refl _
  | @app f a ihf iha =>
    intro ρ₁ ρ₂ h
    exact ValEq.app (ihf ρ₁ ρ₂ h) (iha ρ₁ ρ₂ h)
  | @lam B b ihB ihb =>
    intro ρ₁ ρ₂ h
    apply ValEq.lam
    intro w
    exact ihb (w :: ρ₁) (w :: ρ₂) (cons_envEq w h)
  | @pi A B ihA ihB =>
    intro ρ₁ ρ₂ h
    apply ValEq.pi (ihA ρ₁ ρ₂ h)
    intro w
    exact ihB (w :: ρ₁) (w :: ρ₂) (cons_envEq w h)
  | @sigma A B ihA ihB =>
    intro ρ₁ ρ₂ h
    apply ValEq.sigma (ihA ρ₁ ρ₂ h)
    intro w
    exact ihB (w :: ρ₁) (w :: ρ₂) (cons_envEq w h)
  | @pair a b iha ihb =>
    intro ρ₁ ρ₂ h
    exact ValEq.pair (iha ρ₁ ρ₂ h) (ihb ρ₁ ρ₂ h)
  | @fst p ihp => intro ρ₁ ρ₂ h; exact ValEq.fst (ihp ρ₁ ρ₂ h)
  | @snd p ihp => intro ρ₁ ρ₂ h; exact ValEq.snd (ihp ρ₁ ρ₂ h)

/-- **Environment action.**  Extending a morphism under one binder and
evaluating in the extended environment is pointwise equivalent to
evaluating in the cons-extended environment. -/
theorem envOf_extSubst_cons (σ : List Tm) (v : Val) (ρ : Env) :
    EnvEq (envOf (extSubst σ) (v :: ρ)) (v :: envOf σ ρ) := by
  intro j
  cases j with
  | zero =>
    have h1 : (envOf (extSubst σ) (v :: ρ))[0]? = some v := by
      simp [envOf, extSubst, eval]
    have h2 : (v :: envOf σ ρ)[0]? = some v := rfl
    simp only [EnvIdxEq, h1, h2]
    exact Or.inr ⟨v, v, rfl, rfl, ValEq.refl v⟩
  | succ j =>
    cases hσ : σ[j]? with
    | none =>
      have h1 : (envOf (extSubst σ) (v :: ρ))[j + 1]? = none := by
        simp [envOf, extSubst, hσ]
      have h2 : (v :: envOf σ ρ)[j + 1]? = none := by simp [envOf, hσ]
      simp only [EnvIdxEq]
      exact Or.inl ⟨h1, h2⟩
    | some s =>
      have hlift : ValEq (eval (raise 1 s) (v :: ρ)) (eval s ρ) := by
        have h := raiseFrom_eval s 0 (v :: ρ)
        simpa [delEnv, raise] using h
      have h1 : (envOf (extSubst σ) (v :: ρ))[j + 1]?
          = some (eval (raise 1 s) (v :: ρ)) := by
        simp [envOf, extSubst, hσ]
      have h2 : (v :: envOf σ ρ)[j + 1]? = some (eval s ρ) := by
        simp [envOf, hσ]
      simp only [EnvIdxEq, h1, h2]
      exact Or.inr ⟨eval (raise 1 s) (v :: ρ), eval s ρ, rfl, rfl, hlift⟩

/-- **Semantic substitution compatibility (full dependent fragment).**
Applying a morphism and then evaluating is extensionally equivalent to
evaluating in the σ-image environment.  This resolves the binder
obstruction of §12.4 up to typed extensional equivalence; the strict
equality of §12.3 remains the stronger theorem on the binder-free
fragment. -/
theorem eval_substList (t : Tm) : ∀ (σ : List Tm) (ρ : Env),
    ValEq (eval (substList σ t) ρ) (eval t (envOf σ ρ)) := by
  induction t with
  | var j =>
    intro σ ρ
    cases hσ : σ[j]? with
    | some s =>
      have h1 : substList σ (Tm.var j) = s := by simp [substList, varImg, hσ]
      have h2 : (envOf σ ρ)[j]? = some (eval s ρ) := by simp [envOf, hσ]
      simp [eval, h1, h2]
      exact ValEq.refl _
    | none =>
      have h1 : substList σ (Tm.var j) = Tm.base 0 := by
        simp [substList, varImg, hσ]
      have h2 : (envOf σ ρ)[j]? = none := by simp [envOf, hσ]
      simp [eval, h1, h2]
      exact ValEq.refl _
  | base n => intro σ ρ; exact ValEq.refl _
  | @app f a ihf iha => intro σ ρ; exact ValEq.app (ihf σ ρ) (iha σ ρ)
  | @lam B b ihB ihb =>
    intro σ ρ
    apply ValEq.lam
    intro w
    have hIH := ihb (extSubst σ) (w :: ρ)
    have hEnv := envOf_extSubst_cons σ w ρ
    have hCong := eval_envEq b (envOf (extSubst σ) (w :: ρ)) (w :: envOf σ ρ) hEnv
    exact ValEq.trans hIH hCong
  | @pi A B ihA ihB =>
    intro σ ρ
    apply ValEq.pi (ihA σ ρ)
    intro w
    have hIH := ihB (extSubst σ) (w :: ρ)
    have hEnv := envOf_extSubst_cons σ w ρ
    have hCong := eval_envEq B (envOf (extSubst σ) (w :: ρ)) (w :: envOf σ ρ) hEnv
    exact ValEq.trans hIH hCong
  | @sigma A B ihA ihB =>
    intro σ ρ
    apply ValEq.sigma (ihA σ ρ)
    intro w
    have hIH := ihB (extSubst σ) (w :: ρ)
    have hEnv := envOf_extSubst_cons σ w ρ
    have hCong := eval_envEq B (envOf (extSubst σ) (w :: ρ)) (w :: envOf σ ρ) hEnv
    exact ValEq.trans hIH hCong
  | @pair a b iha ihb => intro σ ρ; exact ValEq.pair (iha σ ρ) (ihb σ ρ)
  | @fst p ihp => intro σ ρ; exact ValEq.fst (ihp σ ρ)
  | @snd p ihp => intro σ ρ; exact ValEq.snd (ihp σ ρ)

/-! ## 14. Semantic weakening

The semantic substitution compatibility established above has a weakening
corollary: extending the environment by one value and raising every free
index by one leaves the value extensionally unchanged. -/

/-- **Body-level threshold lifting under a cons.**  Evaluating a body in
`v :: ρ` is extensionally equivalent to evaluating the threshold-1 lift
`raiseFrom 1 1 b` in `v :: w :: ρ`.  No body induction hypothesis is
needed: this is `raiseFrom_eval` at threshold `1`, re-indexed by
`delEnv (v :: w :: ρ) 1 = v :: ρ`. -/
theorem eval_raiseFrom_cons (b : Tm) : ∀ (ρ : Env) (w v : Val),
    ValEq (eval b (v :: ρ)) (eval (raiseFrom 1 1 b) (v :: w :: ρ)) := by
  intro ρ w v
  have h1 := raiseFrom_eval b 1 (v :: w :: ρ)
  have h2 : delEnv (v :: w :: ρ) 1 = v :: ρ := by simp [delEnv]
  exact ValEq.trans (ValEq.symm (ValEq.of_eq (congrArg (eval b) h2))) (ValEq.symm h1)

/-- **Semantic weakening.**  Extending the environment by one value and
raising every free index by one leaves the value extensionally unchanged:
`ValEq (eval t ρ) (eval (raise 1 t) (w :: ρ))`.  Term induction; the
binder cases apply the extensional `ValEq.lam`/`pi`/`sigma` generators to
`eval_raiseFrom_cons`, so no body induction hypothesis is needed. -/
theorem eval_weaken (t : Tm) : ∀ (ρ : Env) (w : Val),
    ValEq (eval t ρ) (eval (raise 1 t) (w :: ρ)) := by
  induction t with
  | var i =>
    intro ρ w
    have hge : i ≥ 0 := Nat.zero_le i
    have hraise : raise 1 (Tm.var i) = Tm.var (i + 1) := by
      simp [raise, raiseFrom, hge]
    rw [hraise]
    simp [eval, List.getElem?_cons_succ]
    exact ValEq.refl _
  | base n => intro ρ w; exact ValEq.refl _
  | @app f a ihf iha => intro ρ w; exact ValEq.app (ihf ρ w) (iha ρ w)
  | @pair a b iha ihb => intro ρ w; exact ValEq.pair (iha ρ w) (ihb ρ w)
  | @fst p ihp => intro ρ w; exact ValEq.fst (ihp ρ w)
  | @snd p ihp => intro ρ w; exact ValEq.snd (ihp ρ w)
  | @lam B b ihB ihb =>
    intro ρ w
    apply ValEq.lam
    intro v
    exact eval_raiseFrom_cons b ρ w v
  | @pi A B ihA ihB =>
    intro ρ w
    exact ValEq.pi (ihA ρ w) (fun v => eval_raiseFrom_cons B ρ w v)
  | @sigma A B ihA ihB =>
    intro ρ w
    exact ValEq.sigma (ihA ρ w) (fun v => eval_raiseFrom_cons B ρ w v)

/-! ## 15. CwF packaging: identity family, identity laws, and composition
infrastructure

The context family, substitution action, and morphism predicate of sections
2–5 are the data of a category-with-families structure on `Ctx`:
objects are telescopes, hom-data are index-aligned morphism lists, and
the action on families is `substList`.  This slice verifies the identity
laws and the extension-functoriality laws that hold for the fragment as
axiomatized, and formalizes the precise scope obstruction that blocks
the unrestricted identity law: the `Has.pair` rule types the second
component in the extended context `A :: Γ` while the pair term itself
lives in `Γ`, so the second component's reference to the pair's first
variable escapes its scope under substitution.  The unrestricted
composition law is discharged by term induction with the morphism pair
quantified inside the motive, so the binder body case instantiates the
induction hypothesis at the extended pair `(extSubst σ, extSubst τ)`
(`substList_compSubst`). -/

/-- **Identity context family.**  `idCtx Γ` lists, at each in-range index,
the variable that index addresses: the identity substitution of `Γ`,
realized by iterating the binder extension `extSubst` from the empty
telescope. -/
def idCtx : Ctx → List Tm
  | [] => []
  | _ :: Γ => extSubst (idCtx Γ)

/-- One-step unfolding of the identity family. -/
theorem idCtx_cons (A : Tm) (Γ : Ctx) : idCtx (A :: Γ) = extSubst (idCtx Γ) := rfl

/-- **Identity entry law.**  The identity substitution maps the variable at
each in-range index to itself, and is out-of-range exactly beyond the
context length. -/
theorem getElem?_idCtx : ∀ (Γ : Ctx) (j : Nat), (idCtx Γ)[j]? =
    if j < Γ.length then some (Tm.var j) else none := by
  intro Γ
  induction Γ with
  | nil => intro j; simp [idCtx]
  | cons A Γ ih =>
    intro j
    cases j with
    | zero => simp [idCtx, extSubst]
    | succ j =>
      have hraise : raise 1 (Tm.var j) = Tm.var (j + 1) := by
        simp [raise, raiseFrom]
      by_cases h : j < Γ.length
      · simp [idCtx, extSubst, ih, h, hraise, List.getElem?_cons_succ,
          List.getElem?_map]
      · simp [idCtx, extSubst, ih, h, List.getElem?_cons_succ,
          List.getElem?_map]

/-- **Lookup range discipline.**  A successful context lookup addresses an
in-range index. -/
theorem lookupCtx_length_of_some : ∀ (Γ : Ctx) (j : Nat) (A : Tm),
    lookupCtx Γ j = some A → j < Γ.length := by
  intro Γ
  induction Γ with
  | nil => intro j A h; cases h
  | cons B Γ ih =>
    intro j A h
    cases j with
    | zero => simp
    | succ j =>
      have h' : Option.map (raise 1) (lookupCtx Γ j) = some A := by
        simpa [lookupCtx] using h
      cases ho : lookupCtx Γ j with
      | none => simp [ho] at h'
      | some s =>
        have hlen : j < Γ.length := ih j s ho
        simp
        omega

/-- **Identity law, full type fragment.**  The identity substitution acts
as the identity on every well-kinded type expression.  `Kind` contains no
pair formation, so no scope obstruction arises here. -/
theorem substList_id_ty : ∀ (Γ : Ctx) (X : Tm), Kind Γ X →
    substList (idCtx Γ) X = X := by
  intro Γ X h
  induction h with
  | base Γ n => rfl
  | @pi Γ A B hA hB ihA ihB =>
    have hext' : extSubst (idCtx Γ) = idCtx (A :: Γ) := (idCtx_cons A Γ).symm
    simp [substList, ihA, hext', ihB]
  | @sigma Γ A B hA hB ihA ihB =>
    have hext' : extSubst (idCtx Γ) = idCtx (A :: Γ) := (idCtx_cons A Γ).symm
    simp [substList, ihA, hext', ihB]

/-- **Pair-free fragment analysis.**  Executable check: `true` exactly when
the term contains a pair-formation subterm. -/
def containsPair : Tm → Bool
  | .var _     => false
  | .base _    => false
  | .app f a   => containsPair f || containsPair a
  | .lam _ b   => containsPair b
  | .pi _ b    => containsPair b
  | .sigma _ b => containsPair b
  | .pair _ _  => true
  | .fst p     => containsPair p
  | .snd p     => containsPair p

/-- **Identity law, pair-free term fragment.**  On every well-typed term
whose syntax contains no pair formation, the identity substitution is the
identity.  The pair case is excluded by the formalized scope obstruction
below; repairing the `Has.pair` rule is the prerequisite for the
unrestricted identity law. -/
theorem substList_id_of_no_pair : ∀ (Γ : Ctx) (t A : Tm), Has Γ t A →
    containsPair t = false → substList (idCtx Γ) t = t := by
  intro Γ t A h
  induction h with
  | @var Γ' j A' hlookup =>
    intro _
    have hlen : j < Γ'.length := lookupCtx_length_of_some Γ' j A' hlookup
    have hget : (idCtx Γ')[j]? = some (Tm.var j) := by
      rw [getElem?_idCtx]; simp [hlen]
    simp [substList, varImg, hget]
  | @app Γ' f a A B hf ha ihf iha =>
    intro np
    have nf : containsPair f = false := by
      cases hcf : containsPair f
      · rfl
      · simp [containsPair, hcf] at np
    have na : containsPair a = false := by
      cases hca : containsPair a
      · rfl
      · simp [containsPair, hca] at np
    simp [substList, ihf nf, iha na]
  | @lam Γ' A b B hK1 hb hK2 ihb =>
    intro np
    simp [containsPair] at np
    have h1 : substList (idCtx Γ') A = A := substList_id_ty Γ' A hK1
    have hext' : extSubst (idCtx Γ') = idCtx (A :: Γ') := (idCtx_cons A Γ').symm
    have h2 : substList (extSubst (idCtx Γ')) b = b := by rw [hext']; exact ihb np
    simp [substList, h1, h2]
  | @pair Γ' a b A B ha hb iha ihb =>
    intro np
    simp [containsPair] at np
  | @fst Γ' p A B hp ihp =>
    intro np
    simp [containsPair] at np
    simp [substList, ihp np]
  | @snd Γ' p A B hp ihp =>
    intro np
    simp [containsPair] at np
    simp [substList, ihp np]

/-- **Obstruction witness (first component).**  `λ (x : Nat). x`, the
identity function on the base type `Nat` under the documented indexing
convention, in the empty context. -/
def obstructionF : Tm := .lam (.base 0) (.var 0)

/-- **Obstruction witness.**  The diagonal pair whose second component
references the pair's own first variable under the `Has.pair` rule, in
the empty context. -/
def obstructionP : Tm := .pair obstructionF (.var 0)

/-- The first component of the obstruction witness is well-typed. -/
theorem obstructionF_has :
    Has [] obstructionF (.pi (.base 0) (.base 0)) :=
  Has.lam (Kind.base [] 0)
    (Has.var (show lookupCtx (.base 0 :: []) 0 = some (.base 0) from by
      simp [lookupCtx, raise, raiseFrom]))
    (Kind.base (.base 0 :: []) 0)

/-- The obstruction witness is well-typed in the empty context: the second
component `var 0` is typed in the extended context, as the `Has.pair` rule
requires. -/
theorem obstructionP_has :
    Has [] obstructionP
      (.sigma (.pi (.base 0) (.base 0)) (.pi (.base 0) (.base 0))) :=
  Has.pair obstructionF_has
    (Has.var (show lookupCtx (.pi (.base 0) (.base 0) :: []) 0
        = some (.pi (.base 0) (.base 0)) from by
      simp [lookupCtx, raise, raiseFrom]))

/-- **Pair scope obstruction (negative result).**  The unrestricted identity
law is FALSE for the fragment as axiomatized: the identity substitution
collapses the pair's escaped reference,

    substList (idCtx []) obstructionP
      = obstructionP with the second component `var 0` replaced by `base 0`.

The `Has.pair` rule must be rescored (second component typed by
`subst a B` in the base context) before the unrestricted identity and
composition laws can hold; until then the identity law is exact on the
pair-free fragment (`substList_id_of_no_pair`). -/
theorem pair_identity_obstruction :
    substList (idCtx []) obstructionP ≠ obstructionP := by decide

/-- **Substitution composition (pointwise action).**  Applying `σ` and then
`τ` is modeled by mapping `substList τ` over the entries of `σ`.  The
term-level composition law `substList_compSubst` is discharged below by
term induction with the morphism pair quantified inside the motive. -/
def compSubst (σ τ : List Tm) : List Tm := σ.map (fun s => substList τ s)

/-- **Lift–substitution commutation (one binder).**  The `m = 0` instance of
the main commutation family: extending a morphism across one binder
commutes with raising a term by one. -/
theorem substList_extSubst_raise (σ : List Tm) (t : Tm) :
    substList (extSubst σ) (raise 1 t) = raise 1 (substList σ t) := by
  simpa [raise, extSubstN] using substList_raiseFrom_extSubstN 0 σ t

/-- **Image composition law.**  Variable images through composed
substitutions are computed pointwise. -/
theorem varImg_compSubst (σ τ : List Tm) (j : Nat) :
    varImg (compSubst σ τ) j = substList τ (varImg σ j) := by
  cases h : σ[j]? with
  | none => simp [varImg, compSubst, substList, h]
  | some s => simp [varImg, compSubst, h]

/-- **Extension functoriality.**  Binder extension preserves substitution
composition. -/
theorem extSubst_compSubst (σ τ : List Tm) :
    extSubst (compSubst σ τ) = compSubst (extSubst σ) (extSubst τ) := by
  have h4 : ∀ (s : Tm), raise 1 (substList τ s)
      = substList (Tm.var 0 :: τ.map (raise 1)) (raise 1 s) :=
    fun s => (substList_extSubst_raise τ s).symm
  have h5 : substList (Tm.var 0 :: τ.map (raise 1)) (Tm.var 0) = Tm.var 0 := by
    simp [substList, varImg]
  have hL : extSubst (compSubst σ τ)
      = Tm.var 0 :: σ.map (fun x => substList (Tm.var 0 :: τ.map (raise 1)) (raise 1 x)) := by
    calc
      extSubst (compSubst σ τ)
        = Tm.var 0 :: (compSubst σ τ).map (raise 1) := rfl
      _ = Tm.var 0 :: σ.map (fun x => raise 1 (substList τ x)) := by
          simp only [compSubst, List.map_map]; rfl
      _ = Tm.var 0 :: σ.map (fun x => substList (Tm.var 0 :: τ.map (raise 1)) (raise 1 x)) := by
          simp only [h4]
  have hR : compSubst (extSubst σ) (extSubst τ)
      = Tm.var 0 :: σ.map (fun x => substList (Tm.var 0 :: τ.map (raise 1)) (raise 1 x)) := by
    calc
      compSubst (extSubst σ) (extSubst τ)
        = (extSubst σ).map (fun s => substList (extSubst τ) s) := rfl
      _ = (Tm.var 0 :: σ.map (raise 1)).map
            (fun s => substList (Tm.var 0 :: τ.map (raise 1)) s) := by
          rw [show extSubst σ = Tm.var 0 :: σ.map (raise 1) from rfl,
              show extSubst τ = Tm.var 0 :: τ.map (raise 1) from rfl]
      _ = substList (Tm.var 0 :: τ.map (raise 1)) (Tm.var 0)
            :: (σ.map (raise 1)).map (fun s => substList (Tm.var 0 :: τ.map (raise 1)) s) := by
          rw [List.map_cons]
      _ = Tm.var 0 :: (σ.map (raise 1)).map (fun s => substList (Tm.var 0 :: τ.map (raise 1)) s) := by
          rw [h5]
      _ = Tm.var 0 :: σ.map (fun x => substList (Tm.var 0 :: τ.map (raise 1)) (raise 1 x)) := by
          simp only [List.map_map]; rfl
  exact hL.trans hR.symm

/-- **Unrestricted substitution composition law.**  Applying the composite
`compSubst σ τ` to any term is the same as applying `σ` and then `τ`.

The proof is term induction with the morphism pair `σ τ` quantified
*inside* the induction motive.  That quantification is what discharges
the binder case: the induction hypothesis for a binder body `b` is
available at every morphism pair, in particular at the extended pair
`(extSubst σ, extSubst τ)`, which `extSubst_compSubst` identifies with
the extension of the composite.  The variable case is
`varImg_compSubst`; the base case is definitional. The quantified induction
motive supplies the extended-morphism instance. The law holds for all terms
and morphism lists, with no well-scopedness side condition because the
action is total. -/
theorem substList_compSubst (t : Tm) : ∀ (σ τ : List Tm),
    substList (compSubst σ τ) t = substList τ (substList σ t) := by
  induction t with
  | var j =>
    intro σ τ
    simp only [substList]
    exact varImg_compSubst σ τ j
  | base n =>
    intro σ τ
    rfl
  | app f a ihf iha =>
    intro σ τ
    simp [substList, ihf, iha]
  | lam A b ihA ihb =>
    intro σ τ
    simp only [substList]
    rw [extSubst_compSubst, ihA, ihb (extSubst σ) (extSubst τ)]
  | pi A B ihA ihB =>
    intro σ τ
    simp only [substList]
    rw [extSubst_compSubst, ihA, ihB (extSubst σ) (extSubst τ)]
  | sigma A B ihA ihB =>
    intro σ τ
    simp only [substList]
    rw [extSubst_compSubst, ihA, ihB (extSubst σ) (extSubst τ)]
  | pair a b iha ihb =>
    intro σ τ
    simp [substList, iha, ihb]
  | fst p ihp =>
    intro σ τ
    simp [substList, ihp]
  | snd p ihp =>
    intro σ τ
    simp [substList, ihp]


/-! ## 16. Has.pair rescoring analysis: identity law versus type uniqueness

The `Has.pair` rule of section 4 types the second component of a dependent
pair in the *extended* context `A :: Γ`, while the pair term itself lives in
the base context `Γ`.  This is the source of the pair-scope obstruction of
section 15: the unrestricted identity law is false for the fragment as
axiomatized (`pair_identity_obstruction`).

The natural rescoring — typing the second component by `subst a B` in the
base context, exactly parallel to dependent application (`Has.app`) and
dependent second projection (`Has.snd`) — restores the unrestricted identity
law.  The cost is that strong type uniqueness no longer holds: the rescored
pair rule constrains only the *fiber* `subst a B` of the second component,
not the *family* `B` itself, so the sigma type `sigma A B` is determined only
up to the fiber.  This is the bundle/fiber distinction of dependent pair
formation; it is an authentic feature of dependent types, not a defect of the
rescoring.

`HasR` below is a **formalized research object**.  It is deliberately *not*
integrated in place of `Has`: the corrected uniqueness metatheorem
(instance-level family determinacy) must be designed before any in-place
integration.  No obligation is silently discharged. -/

/-- **Rescored pair-formation judgment.**  Parallel to `Has` (section 4),
except that the second component of a dependent pair is typed by `subst a B`
in the base context — as in `Has.app` and `Has.snd` — rather than in the
extended context `A :: Γ`. -/
inductive HasR : Ctx → Tm → Tm → Prop where
  | var {Γ : Ctx} {j : Nat} {A : Tm} :
      lookupCtx Γ j = some A → HasR Γ (.var j) A
  | app {Γ : Ctx} {f a A B : Tm} :
      HasR Γ f (.pi A B) → HasR Γ a A → HasR Γ (.app f a) (subst a B)
  | lam {Γ : Ctx} {A b B : Tm} :
      Kind Γ A → HasR (A :: Γ) b B → Kind (A :: Γ) B →
      HasR Γ (.lam A b) (.pi A B)
  | pair {Γ : Ctx} {a b A B : Tm} :
      HasR Γ a A → HasR Γ b (subst a B) →
      HasR Γ (.pair a b) (.sigma A B)
  | fst {Γ : Ctx} {p : Tm} {A B : Tm} :
      HasR Γ p (.sigma A B) → HasR Γ (.fst p) A
  | snd {Γ : Ctx} {p : Tm} {A B : Tm} :
      HasR Γ p (.sigma A B) → HasR Γ (.snd p) (subst (Tm.fst p) B)

/-- **Unrestricted identity law for the rescored judgment.**  Applying the
identity substitution `idCtx Γ` to any `HasR`-typed term is the identity.

The proof is `HasR`-induction.  Because the statement quantifies over all
three indices (`Γ`, `t`, `A`) before the induction, the induction hypothesis
for a binder body is available at the *extended* identity context
`idCtx (A :: Γ)`, which `idCtx_cons` identifies with `extSubst (idCtx Γ)`;
the binder case therefore closes without a side condition.  This is the same
generalization pattern as the audited pair-free identity law
`substList_id_of_no_pair`, extended here to the full rescored fragment. -/
theorem substList_idR : ∀ (Γ : Ctx) (t A : Tm), HasR Γ t A →
    substList (idCtx Γ) t = t := by
  intro Γ t A h
  induction h with
  | @var Γ' j A' hlookup =>
    have hlen : j < Γ'.length := lookupCtx_length_of_some Γ' j A' hlookup
    have hget : (idCtx Γ')[j]? = some (Tm.var j) := by
      rw [getElem?_idCtx]; simp [hlen]
    simp [substList, varImg, hget]
  | @app Γ' f a A B hf ha ihf iha => simp [substList, ihf, iha]
  | @lam Γ' A b B hK1 hb hK2 ihb =>
    have h1 : substList (idCtx Γ') A = A := substList_id_ty Γ' A hK1
    have hext' : extSubst (idCtx Γ') = idCtx (A :: Γ') := (idCtx_cons A Γ').symm
    have h2 : substList (extSubst (idCtx Γ')) b = b := by rw [hext']; exact ihb
    simp [substList, h1, h2]
  | @pair Γ' a b A B ha hb iha ihb => simp [substList, iha, ihb]
  | @fst Γ' p A B hp ihp => simp [substList, ihp]
  | @snd Γ' p A B hp ihp => simp [substList, ihp]

/-! ### 16.1 The uniqueness-failure witness

The witness exploits that `u = λx. x` is idempotent under its own
substitution: `subst u (var 0) = u` and `subst u u = u`.  Hence the two
families `var 0` and `u` have the *same instance* `subst u · = u`, so the
single pair term `⟨u, var 0⟩` is `HasR`-typed at the two distinct sigma
types `sigma P (var 0)` and `sigma P u`.  Strong type uniqueness fails; only
instance-level determinacy survives. -/

/-- The witness term `u = λx. x`. -/
def rescoringU : Tm := .lam (.base 0) (.var 0)

/-- The witness family base `P = Nat → Nat`. -/
def rescoringP : Tm := .pi (.base 0) (.base 0)

/-- `var 0 ≠ u` (decidable). -/
theorem rescoring_var0_ne_u : Tm.var 0 ≠ rescoringU := by decide

/-- `u` is invariant under raising (its body binder keeps `var 0` in range). -/
theorem rescoring_raise_one_u : raise 1 rescoringU = rescoringU := by
  simp [rescoringU, raise, raiseFrom]

/-- `P` is invariant under raising (a base-only type). -/
theorem rescoring_raise_one_p : raise 1 rescoringP = rescoringP := by
  simp [rescoringP, raise, raiseFrom]

/-- `subst u (var 0) = u`: `u` is idempotent at the variable `var 0`. -/
theorem rescoring_subst_u_at_var0 :
    subst rescoringU (Tm.var 0) = rescoringU := by
  simp [rescoringU, subst, substCut]

/-- `subst u u = u`: `u` is idempotent at itself (`u` is closed). -/
theorem rescoring_subst_u_at_u :
    subst rescoringU rescoringU = rescoringU := by
  simp [rescoringU, subst, substCut]

/-- `u : P` in the context `[u]` (the lam rule; the body `var 0` has type
`base 0` in the extended context, and `P = pi (base 0) (base 0)`). -/
theorem rescoring_u_has : HasR [rescoringU] rescoringU rescoringP :=
  HasR.lam (Kind.base [rescoringU] 0)
    (HasR.var (by simp [lookupCtx, raise, raiseFrom]))
    (Kind.base (Tm.base 0 :: [rescoringU]) 0)

/-- `var 0 : u` in the context `[u]` (the variable `var 0` has type `u`). -/
theorem rescoring_var0_has : HasR [rescoringU] (Tm.var 0) rescoringU :=
  HasR.var (by simp [lookupCtx, rescoring_raise_one_u])

/-- First derivation: `⟨u, var 0⟩ : sigma P (var 0)`. -/
theorem rescoring_pair_deriv1 :
    HasR [rescoringU] (.pair rescoringU (Tm.var 0))
      (Tm.sigma rescoringP (Tm.var 0)) :=
  HasR.pair rescoring_u_has
    (by rw [rescoring_subst_u_at_var0]; exact rescoring_var0_has)

/-- Second derivation: `⟨u, var 0⟩ : sigma P u`. -/
theorem rescoring_pair_deriv2 :
    HasR [rescoringU] (.pair rescoringU (Tm.var 0))
      (Tm.sigma rescoringP rescoringU) :=
  HasR.pair rescoring_u_has
    (by rw [rescoring_subst_u_at_u]; exact rescoring_var0_has)

/-- The two sigma types are distinct (`var 0 ≠ u`). -/
theorem rescoring_types_differ :
    Tm.sigma rescoringP (Tm.var 0) ≠ Tm.sigma rescoringP rescoringU := by
  intro h
  exact rescoring_var0_ne_u (Tm.sigma.inj h).2

/-- **Negative result: strong type uniqueness fails for the rescoring.**  The
single pair term `⟨u, var 0⟩` is `HasR`-typed at two distinct sigma types.
The rescored pair rule determines only the fiber `subst a B`, not the family
`B`, so the bundle `sigma A B` is not uniquely recoverable from the
derivation.  This is the precise sense in which the rescoring trades strong
uniqueness for the identity law. -/
theorem rescoring_uniqueness_failure :
    ∃ (A B : Tm), HasR [rescoringU] (.pair rescoringU (Tm.var 0)) A ∧
      HasR [rescoringU] (.pair rescoringU (Tm.var 0)) B ∧ A ≠ B :=
  ⟨Tm.sigma rescoringP (Tm.var 0), Tm.sigma rescoringP rescoringU,
   rescoring_pair_deriv1, rescoring_pair_deriv2, rescoring_types_differ⟩
/-! ### 16.2 Instance-level family determinacy: negative result and scoped rescue

The uniqueness-failure witness of 16.1 varies only the *family* of the sigma
type while holding the base fixed.  A stronger analysis shows the *base* is
equally undetermined: using the witness pair itself as the first component of
a further dependent pair, the two derivations assign the pair distinct sigma
bases.  The conjectured instance-level family-determinacy metatheorem

```
HasR Γ (pair a b) (sigma A B) → HasR Γ (pair a b) (sigma A' B')
  → A = A' ∧ subst a B = subst a B'
```

is therefore **false** in general (`rescoring_instance_determinacy_false`).
Instance-level determinacy is recovered only under an explicit uniqueness
hypothesis on the two components
(`rescoring_determinacy_of_unique`).  Characterizing the fragment on which
the components provably have unique types remains open; section 16.3
exhibits the rigid fragment as a principled syntactic source. -/

/-- `subst a u = u` for the witness pair `a = ⟨u, var 0⟩`: the pair's own
`var 0` occurrence is bound inside `u = λx. x`, so substituting `a` for
`var 0` in `u` leaves `u` unchanged. -/
theorem rescoring_subst_witnesspair_at_u :
    subst (Tm.pair rescoringU (Tm.var 0)) rescoringU = rescoringU := by
  simp [rescoringU, subst, substCut]

/-- The nested witness: the rescoring witness pair `⟨u, var 0⟩` used as the
first component of a further dependent pair `⟨⟨u, var 0⟩, var 0⟩`. -/
def rescoringNested : Tm := .pair (Tm.pair rescoringU (Tm.var 0)) (Tm.var 0)

/-- Nested derivation 1: the nested witness has type
`sigma (sigma P (var 0)) u`. -/
theorem rescoring_nested_deriv1 :
    HasR [rescoringU] rescoringNested
      (Tm.sigma (Tm.sigma rescoringP (Tm.var 0)) rescoringU) :=
  HasR.pair rescoring_pair_deriv1
    (by rw [rescoring_subst_witnesspair_at_u]; exact rescoring_var0_has)

/-- Nested derivation 2: the nested witness has type
`sigma (sigma P u) u`. -/
theorem rescoring_nested_deriv2 :
    HasR [rescoringU] rescoringNested
      (Tm.sigma (Tm.sigma rescoringP rescoringU) rescoringU) :=
  HasR.pair rescoring_pair_deriv2
    (by rw [rescoring_subst_witnesspair_at_u]; exact rescoring_var0_has)

/-- **Negative result: instance-level family determinacy is false.**  The
base of the sigma type is not determined by the pair term.  The two nested
derivations of `⟨⟨u, var 0⟩, var 0⟩` assign the distinct bases
`sigma P (var 0)` and `sigma P u`; hence no hypothesis-free metatheorem of
the form `A = A' ∧ subst a B = subst a B'` can hold for `HasR`. -/
theorem rescoring_instance_determinacy_false :
    ∃ (Γ : Ctx) (t A B A' B' : Tm),
      HasR Γ t (Tm.sigma A B) ∧
      HasR Γ t (Tm.sigma A' B') ∧
      A ≠ A' :=
  ⟨[rescoringU], rescoringNested,
   Tm.sigma rescoringP (Tm.var 0), rescoringU,
   Tm.sigma rescoringP rescoringU, rescoringU,
   rescoring_nested_deriv1, rescoring_nested_deriv2, rescoring_types_differ⟩

/-- A term has a unique type in context Γ. -/
def rescoringUniqueType (Γ : Ctx) (t : Tm) : Prop :=
  ∀ (A A' : Tm), HasR Γ t A → HasR Γ t A' → A = A'

/-- **Scoped rescue: instance-level determinacy under component uniqueness.**
When both components have unique types, the pair's sigma base and fiber are
determined.  Together with `rescoring_instance_determinacy_false` this is
the exact boundary of instance-level determinacy for the rescoring: the
hypothesis-free statement is false, and component uniqueness is a sufficient
condition.  Whether the uniqueness hypothesis can be replaced by a syntactic
fragment check is answered affirmatively in section 16.3: rigidity of
both components suffices (`rescoring_determinacy_of_rigid`). -/
theorem rescoring_determinacy_of_unique :
    ∀ (Γ : Ctx) (a b A B A' B' : Tm),
      rescoringUniqueType Γ a → rescoringUniqueType Γ b →
      HasR Γ (.pair a b) (.sigma A B) →
      HasR Γ (.pair a b) (.sigma A' B') →
      A = A' ∧ subst a B = subst a B' := by
  intro Γ a b A B A' B' hua hub h h'
  cases h with
  | pair ha hb =>
    cases h' with
    | pair ha' hb' =>
      exact ⟨hua A A' ha ha', hub (subst a B) (subst a B') hb hb'⟩

/-! ### 16.3 The rigid fragment: a syntactic source of component uniqueness

The scoped rescue `rescoring_determinacy_of_unique` requires an explicit
uniqueness hypothesis on the two components of the pair.  This section
exhibits a principled syntactic fragment on which the hypothesis is
discharged automatically.  The sole source of `HasR` type non-uniqueness
is the pair rule `HasR.pair`, which determines only the fiber `subst a B`
and not the family `B` (`rescoring_instance_determinacy_false`).  The
**rigid** fragment — variables, application, lambda abstraction, and the
two projections — excludes pair formation and every term built from it,
so type inversion on it is structural and deterministic. -/

/-- The rigid fragment: terms built from variables, application, lambda
abstraction, and the two projections, without dependent pair formation. -/
inductive Rigid : Ctx → Tm → Prop where
  | var {Γ : Ctx} {j : Nat} : Rigid Γ (.var j)
  | app {Γ : Ctx} {f x : Tm} : Rigid Γ f → Rigid Γ x → Rigid Γ (.app f x)
  | lam {Γ : Ctx} {A b : Tm} : Rigid (A :: Γ) b → Rigid Γ (.lam A b)
  | fst {Γ : Ctx} {p : Tm} : Rigid Γ p → Rigid Γ (.fst p)
  | snd {Γ : Ctx} {p : Tm} : Rigid Γ p → Rigid Γ (.snd p)

/-- **Rigid type uniqueness.**  Every rigid term has at most one `HasR`
type.  The proof is structural induction on the rigidity derivation.
The variable case uses the determinacy of `lookupCtx`.  The application
case recovers the function type by invertibility of `Tm.pi` and lifts
the family equality through `subst`.  The lambda case recovers the
codomain family by invertibility of `Tm.pi`.  The projection cases
recover the sigma base, resp. fiber, by invertibility of `Tm.sigma`.
The pair rule — the sole source of non-uniqueness — is absent by
construction. -/
theorem rigid_type_unique : ∀ (Γ : Ctx) (t : Tm), Rigid Γ t →
    ∀ (A A' : Tm), HasR Γ t A → HasR Γ t A' → A = A' := by
  intro Γ t hr
  induction hr with
  | var =>
    intro A A' h h'
    cases h with
    | @var _ j _ hv =>
      cases h' with
      | @var _ _ _ hv' => exact Option.some.inj (hv.symm.trans hv')
  | @app _ f x hrf hrx ihf ihx =>
    intro A A' h h'
    cases h with
    | @app _ _ _ A₁ B₁ hf _ =>
      cases h' with
      | @app _ _ _ A₁' B₁' hf' _ =>
        have e := ihf (Tm.pi A₁ B₁) (Tm.pi A₁' B₁') hf hf'
        exact congrArg (subst x) (Tm.pi.inj e |>.2)
  | @lam _ A b hb ihb =>
    intro A₁ A₁' h h'
    cases h with
    | @lam _ _ _ B hK1 hH hK2 =>
      cases h' with
      | @lam _ _ _ B' _ hH' _ =>
        exact congrArg (Tm.pi A) (ihb B B' hH hH')
  | @fst _ p hp ihp =>
    intro A A' h h'
    cases h with
    | @fst _ _ _ B hpB =>
      cases h' with
      | @fst _ _ _ B' hpB' =>
        exact Tm.sigma.inj (ihp (Tm.sigma A B) (Tm.sigma A' B') hpB hpB') |>.1
  | @snd _ p hp ihp =>
    intro A A' h h'
    cases h with
    | @snd _ _ A₁ B₁ hp =>
      cases h' with
      | @snd _ _ A₁' B₁' hp' =>
        have e := ihp (Tm.sigma A₁ B₁) (Tm.sigma A₁' B₁') hp hp'
        exact congrArg (subst (Tm.fst p)) (Tm.sigma.inj e |>.2)

/-- **Bridge to the rescoring interface.**  Rigidity is exactly the
component-uniqueness hypothesis of the scoped rescue. -/
theorem rescoringUniqueType_of_rigid : ∀ (Γ : Ctx) (t : Tm),
    Rigid Γ t → rescoringUniqueType Γ t :=
  rigid_type_unique

/-- **Instance-level determinacy on the rigid fragment.**  A dependent
pair whose two components are both rigid has a determined sigma base and
fiber.  Together with `rescoring_instance_determinacy_false` — whose
witness has a nested pair component — this locates the determinacy
boundary exactly: determinacy holds on the rigid fragment and fails once
a component is itself a pair. -/
theorem rescoring_determinacy_of_rigid :
    ∀ (Γ : Ctx) (a b A B A' B' : Tm),
      Rigid Γ a → Rigid Γ b →
      HasR Γ (.pair a b) (.sigma A B) →
      HasR Γ (.pair a b) (.sigma A' B') →
      A = A' ∧ subst a B = subst a B' := by
  intro Γ a b A B A' B' ha hb h h'
  exact rescoring_determinacy_of_unique Γ a b A B A' B'
    (rescoringUniqueType_of_rigid Γ a ha)
    (rescoringUniqueType_of_rigid Γ b hb) h h'

/-- **Non-vacuity: the rigid fragment is inhabited.**  In the context
`[base 0, base 0]` the pair `⟨var 0, var 1⟩` is `HasR`-typed at
`sigma (base 0) (base 0)` with both components rigid. -/
theorem rigid_pair_inhabited :
    HasR [Tm.base 0, Tm.base 0]
      (.pair (Tm.var 0) (Tm.var 1))
      (.sigma (Tm.base 0) (Tm.base 0)) :=
  HasR.pair
    (HasR.var (by simp [lookupCtx, raise, raiseFrom]))
    (by
      have hsub : subst (Tm.var 0) (Tm.base 0) = Tm.base 0 := rfl
      rw [hsub]
      exact HasR.var (by simp [lookupCtx, raise, raiseFrom]))

/-- **A concrete instance of the rigid rescue.**  Applying the rigid
determinacy metatheorem to the inhabited rigid pair. -/
theorem rigid_pair_determinacy_instance :
    ∀ (A B A' B' : Tm),
      HasR [Tm.base 0, Tm.base 0]
        (.pair (Tm.var 0) (Tm.var 1)) (.sigma A B) →
      HasR [Tm.base 0, Tm.base 0]
        (.pair (Tm.var 0) (Tm.var 1)) (.sigma A' B') →
      A = A' ∧ subst (Tm.var 0) B = subst (Tm.var 0) B' :=
    fun A B A' B' h h' =>
      rescoring_determinacy_of_rigid [Tm.base 0, Tm.base 0]
        (Tm.var 0) (Tm.var 1) A B A' B' Rigid.var Rigid.var h h'

/-! ### 16.4 Computational generators for extensional equivalence

Section 13's `ValEq` related closures and dependent formers only through
pointwise agreement of their bodies, and related projections only through
componentwise congruence: the relation validated *shape*, but not
*computation*.  It could not relate a suspended redex to its reduct, nor a
suspended projection to the selected component.  The three computational
generators added to `ValEq` itself close exactly this gap:

    beta     :  ValEq (.app (.lam ρ b) v) (eval b (v :: ρ))
    fstPair  :  ValEq (.fst (.pair a b)) a
    sndPair  :  ValEq (.snd (.pair a b)) b

Adding generators is monotone: every derivation in the pre-existing
relation remains a derivation, so the section 13 and 14 theorems are
unchanged.  As for the section 13 generators, soundness of the new
generators (each preserves the intended extensional semantics) is a
metatheoretic argument; the relation is used only in the sound direction. -/

/-- Diagonal environment equivalence. -/
theorem envEq_refl (ρ : Env) : EnvEq ρ ρ := by
  intro j
  cases hj : ρ[j]? with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some v => exact Or.inr ⟨v, v, rfl, rfl, ValEq.refl v⟩

/-- Cons extension with extensionally related heads.  Generalizes
`cons_envEq`, whose head entry is the same value on both sides. -/
theorem cons_envEq_valEq {w₁ w₂ : Val} (hw : ValEq w₁ w₂) {ρ₁ ρ₂ : Env}
    (h : EnvEq ρ₁ ρ₂) : EnvEq (w₁ :: ρ₁) (w₂ :: ρ₂) := by
  intro j
  cases j with
  | zero => exact Or.inr ⟨w₁, w₂, rfl, rfl, hw⟩
  | succ j => exact h j

/-- **Computational witness (beta).**  A constant closure applied to any
argument is extensionally equivalent to its body, with no hypothesis:
the reduct is `base 7` by evaluation. -/
theorem valEq_beta_witness :
    ValEq (.app (.lam [] (.base 7)) (.base 0)) (.base 7) :=
  ValEq.beta

/-- **Computational witness (first projection).**  The first projection of
a pair is extensionally equivalent to the first component, with no
hypothesis. -/
theorem valEq_fstPair_witness :
    ValEq (.fst (.pair (.base 1) (.base 2))) (.base 1) :=
  ValEq.fstPair

/-- **Computational witness (second projection).** -/
theorem valEq_sndPair_witness :
    ValEq (.snd (.pair (.base 1) (.base 2))) (.base 2) :=
  ValEq.sndPair

/-- **Conditional pair-eta on the pair-headed fragment.**  A pair is
extensionally equivalent to the pair of its own projections.  Unconditional
eta is unavailable: for a closure-headed `p`, `.fst p` and `.snd p` are
stuck and `p` need not be a pair. -/
theorem valEq_pair_eta_pair_headed {a b : Val} :
    ValEq (.pair (.fst (.pair a b)) (.snd (.pair a b))) (.pair a b) :=
  ValEq.pair (@ValEq.fstPair a b) (@ValEq.sndPair a b)

/-- **Beta bridge (derived rule).**  Two closure applications whose bodies
agree pointwise are extensionally related; the derivation passes through
the beta reducts.  The same statement also follows from the structural
`ValEq.app`/`ValEq.lam` generators; the present derivation is the
computational one and exhibits the reducts explicitly. -/
theorem valEq_beta_app_congr {ρ₁ ρ₂ : Env} {b₁ b₂ : Tm} {a : Val}
    (h : ∀ v, ValEq (eval b₁ (v :: ρ₁)) (eval b₂ (v :: ρ₂))) :
    ValEq (.app (.lam ρ₁ b₁) a) (.app (.lam ρ₂ b₂) a) :=
  ValEq.trans (@ValEq.beta ρ₁ b₁ a)
    (ValEq.trans (h a) (@ValEq.symm _ _ (@ValEq.beta ρ₂ b₂ a)))

/-- **First-projection congruence.**  The second component is
unconstrained; the pre-existing `ValEq.fst` congruence cannot prove this
statement without a relation between the two second components, so the
`fstPair` generator is essential. -/
theorem valEq_fst_pair_congr {a₁ b₁ a₂ b₂ : Val} (h : ValEq a₁ a₂) :
    ValEq (.fst (.pair a₁ b₁)) (.fst (.pair a₂ b₂)) :=
  ValEq.trans (@ValEq.fstPair a₁ b₁)
    (ValEq.trans h (@ValEq.symm _ _ (@ValEq.fstPair a₂ b₂)))

/-- **Second-projection congruence.**  Dual to `valEq_fst_pair_congr`;
the `sndPair` generator is essential. -/
theorem valEq_snd_pair_congr {a₁ b₁ a₂ b₂ : Val} (h : ValEq b₁ b₂) :
    ValEq (.snd (.pair a₁ b₁)) (.snd (.pair a₂ b₂)) :=
  ValEq.trans (@ValEq.sndPair a₁ b₁)
    (ValEq.trans h (@ValEq.symm _ _ (@ValEq.sndPair a₂ b₂)))

/-- **Full application congruence through the beta reducts.**  Related
closures applied to related arguments are related: beta-reduce both sides,
bridge the reducts with the pointwise body agreement and the environment
congruence, and beta-expand back.  (This derived rule also follows from
the structural `ValEq.app`/`ValEq.lam` generators; the beta route is the
computational one.) -/
theorem valEq_app_congr {ρ₁ ρ₂ : Env} {b₁ b₂ : Tm} {a₁ a₂ : Val}
    (h : ∀ v, ValEq (eval b₁ (v :: ρ₁)) (eval b₂ (v :: ρ₂)))
    (ha : ValEq a₁ a₂) :
    ValEq (.app (.lam ρ₁ b₁) a₁) (.app (.lam ρ₂ b₂) a₂) :=
  ValEq.trans (@ValEq.beta ρ₁ b₁ a₁)
    (ValEq.trans (h a₁)
      (ValEq.trans
        (eval_envEq b₂ (a₁ :: ρ₂) (a₂ :: ρ₂)
          (cons_envEq_valEq ha (envEq_refl ρ₂)))
        (@ValEq.symm _ _ (@ValEq.beta ρ₂ b₂ a₂))))

/- The adversarial non-collapse check — `ValEq (.base 0) (.base 1)` is
not derivable — remains true for the completed relation: any derivation
bottoms out at a common redex, and the beta decompositions of an
application-headed value are unique by constructor injectivity.
The non-collapse argument is not mechanized here. Unconditional pair-eta is false; the
pair-headed fragment version above is the strongest available form. -/

end Morph.Dependent
