/-
  MorphExecutableRefinement.lean

  Executable Lean 4 reference implementation and semantic-preservation /
  refinement metatheory for MORPH's bounded executable fragment:
  1. Concrete integer/propositional Core IR with explicit denotational semantics
     and relation-alias normalization (`≥` ↔ `≤`, `>` ↔ `<`).
  2. Token-safe TeX `|e|` and `\lvert ... \rvert` delimiter parser with
     fail-closed ambiguity rejection and exact absolute-value semantics.
  3. Hygienic anonymous `Since` desugaring with total fresh-name generation,
     non-shadowing, explicit-name preservation, and bidirectional proof-state
     semantic equivalence.
  4. Executable lowering from Python (`with assume` / `have` / `return`),
     TeX (`Have` / named & anonymous `Since` / `|e|`), and experimental
     Discourse (`Assume` / `Have` / `Since` / `Goal`) into a shared Core IR
     and concrete Lean-fragment target emitter, with end-to-end soundness and
     concrete non-vacuity witnesses (positive acceptance + false rejection).
  5. Non-tautological certificate boundary theorem with explicit counterexamples
     proving that syntax checks alone, drifted statements, or dirty axioms do
     not imply target semantic validity.

  Honest scope note:
  This module verifies the Lean executable reference implementation and its
  abstract-to-target theorems. It does NOT constitute a mechanized refinement
  proof of the external Python implementation in `src/morph/`; correspondence
  with Python is tested separately via differential tests.
-/

namespace MorphExecutableRefinement

-- ============================================================================
-- Section 1: Concrete Core Expressions, Propositions, and Denotational Semantics
-- ============================================================================

/-- Total integer absolute value without external Mathlib dependencies. -/
def absInt (n : Int) : Int :=
  if n < 0 then -n else n

theorem absInt_nonneg (n : Int) : 0 ≤ absInt n := by
  unfold absInt
  split <;> omega

theorem absInt_zero : absInt 0 = 0 := by
  decide

inductive CoreExpr where
  | lit (n : Int)
  | var (x : String)
  | add (e₁ e₂ : CoreExpr)
  | sub (e₁ e₂ : CoreExpr)
  | mul (e₁ e₂ : CoreExpr)
  | neg (e : CoreExpr)
  | abs (e : CoreExpr)
  deriving Repr, DecidableEq

inductive CmpOp where
  | eq | ne | le | lt | ge | gt
  deriving Repr, DecidableEq

inductive CoreProp where
  | pTrue
  | pFalse
  | pVar (name : String)
  | cmp (op : CmpOp) (lhs rhs : CoreExpr)
  | pAnd (p q : CoreProp)
  | pOr (p q : CoreProp)
  | pImp (p q : CoreProp)
  | pNot (p : CoreProp)
  deriving Repr, DecidableEq

def evalExpr (vEnv : String → Int) : CoreExpr → Int
  | .lit n => n
  | .var x => vEnv x
  | .add e₁ e₂ => evalExpr vEnv e₁ + evalExpr vEnv e₂
  | .sub e₁ e₂ => evalExpr vEnv e₁ - evalExpr vEnv e₂
  | .mul e₁ e₂ => evalExpr vEnv e₁ * evalExpr vEnv e₂
  | .neg e => -(evalExpr vEnv e)
  | .abs e => absInt (evalExpr vEnv e)

def evalCmp : CmpOp → Int → Int → Prop
  | .eq, a, b => a = b
  | .ne, a, b => a ≠ b
  | .le, a, b => a ≤ b
  | .lt, a, b => a < b
  | .ge, a, b => a ≥ b
  | .gt, a, b => a > b

def evalProp (vEnv : String → Int) (pEnv : String → Prop) : CoreProp → Prop
  | .pTrue => True
  | .pFalse => False
  | .pVar x => pEnv x
  | .cmp op l r => evalCmp op (evalExpr vEnv l) (evalExpr vEnv r)
  | .pAnd p q => evalProp vEnv pEnv p ∧ evalProp vEnv pEnv q
  | .pOr p q => evalProp vEnv pEnv p ∨ evalProp vEnv pEnv q
  | .pImp p q => evalProp vEnv pEnv p → evalProp vEnv pEnv q
  | .pNot p => ¬ evalProp vEnv pEnv p

/-- Executable relation-alias normalization (`a ≥ b` ↦ `b ≤ a`, `a > b` ↦ `b < a`). -/
def normalizeRel : CoreProp → CoreProp
  | .pTrue => .pTrue
  | .pFalse => .pFalse
  | .pVar x => .pVar x
  | .cmp .ge l r => .cmp .le r l
  | .cmp .gt l r => .cmp .lt r l
  | .cmp op l r => .cmp op l r
  | .pAnd p q => .pAnd (normalizeRel p) (normalizeRel q)
  | .pOr p q => .pOr (normalizeRel p) (normalizeRel q)
  | .pImp p q => .pImp (normalizeRel p) (normalizeRel q)
  | .pNot p => .pNot (normalizeRel p)

theorem normalizeRel_preserves_semantics (vEnv : String → Int) (pEnv : String → Prop) (P : CoreProp) :
    evalProp vEnv pEnv (normalizeRel P) ↔ evalProp vEnv pEnv P := by
  induction P with
  | pTrue => simp [normalizeRel, evalProp]
  | pFalse => simp [normalizeRel, evalProp]
  | pVar x => simp [normalizeRel, evalProp]
  | cmp op l r =>
      cases op <;> simp [normalizeRel, evalProp, evalCmp]
  | pAnd p q ihp ihq =>
      simp [normalizeRel, evalProp, ihp, ihq]
  | pOr p q ihp ihq =>
      simp [normalizeRel, evalProp, ihp, ihq]
  | pImp p q ihp ihq =>
      simp [normalizeRel, evalProp, ihp, ihq]
  | pNot p ihp =>
      simp [normalizeRel, evalProp, ihp]

theorem normalizeRel_idempotent (P : CoreProp) :
    normalizeRel (normalizeRel P) = normalizeRel P := by
  induction P with
  | pTrue | pFalse | pVar _ => rfl
  | cmp op l r => cases op <;> rfl
  | pAnd p q ihp ihq => simp [normalizeRel, ihp, ihq]
  | pOr p q ihp ihq => simp [normalizeRel, ihp, ihq]
  | pImp p q ihp ihq => simp [normalizeRel, ihp, ihq]
  | pNot p ihp => simp [normalizeRel, ihp]

-- ============================================================================
-- Section 2: Token-Safe TeX `|e|` / `\lvert ... \rvert` Parser & Alias Normalization
-- ============================================================================

inductive TexTok where
  | tInt (n : Int)
  | tVar (x : String)
  | tPlus
  | tMinus
  | tMul
  | tBar        -- raw `|`
  | tLVert      -- explicit `\lvert`
  | tRVert      -- explicit `\rvert`
  | tLParen
  | tRParen
  deriving Repr, DecidableEq

inductive TexRelTok where
  | rLe         -- `\le`, `\leq`, `<=`
  | rGe         -- `\ge`, `\geq`, `>=`
  | rEq         -- `=`
  | rNe         -- `\ne`, `\neq`, `!=`
  deriving Repr, DecidableEq

def lowerTexRelTok : TexRelTok → CmpOp
  | .rLe => .le
  | .rGe => .ge
  | .rEq => .eq
  | .rNe => .ne

/-- Extract the token slice inside matching `\lvert ... \rvert` (allows explicit nesting). -/
def splitLVert (depth : Nat) (acc : List TexTok) : List TexTok → Option (List TexTok × List TexTok)
  | [] => none
  | .tLVert :: rest => splitLVert (depth + 1) (.tLVert :: acc) rest
  | .tRVert :: rest =>
      match depth with
      | 0 => some (acc.reverse, rest)
      | d + 1 => splitLVert d (.tRVert :: acc) rest
  | t :: rest => splitLVert depth (t :: acc) rest

/-- Extract the token slice inside a raw `|...|` pair.
    Fail-closed: rejects unclosed `|`, empty `||`, nested raw `|`, and adjacent `|...||...|`. -/
def splitRawBar (pdepth : Nat) (acc : List TexTok) : List TexTok → Option (List TexTok × List TexTok)
  | [] => none
  | .tLParen :: rest => splitRawBar (pdepth + 1) (.tLParen :: acc) rest
  | .tRParen :: rest =>
      match pdepth with
      | 0 => none
      | d + 1 => splitRawBar d (.tRParen :: acc) rest
  | .tBar :: rest =>
      if pdepth == 0 then
        let inner := acc.reverse
        if inner.isEmpty then
          none
        else if inner.any (· == .tBar) then
          none
        else
          match rest with
          | .tBar :: _ => none  -- adjacent `|...||...|` without explicit operator
          | _ => some (inner, rest)
      else
        none  -- nested raw `|` inside parens of a raw bar is rejected fail-closed
  | t :: rest => splitRawBar pdepth (t :: acc) rest

/-- Extract matching `(...)` slice. -/
def splitParen (depth : Nat) (acc : List TexTok) : List TexTok → Option (List TexTok × List TexTok)
  | [] => none
  | .tLParen :: rest => splitParen (depth + 1) (.tLParen :: acc) rest
  | .tRParen :: rest =>
      match depth with
      | 0 => some (acc.reverse, rest)
      | d + 1 => splitParen d (.tRParen :: acc) rest
  | t :: rest => splitParen depth (t :: acc) rest

/-- Fuel-bounded total recursive-descent parser for token-safe TeX arithmetic expressions
    supporting `+`, `-`, `*`, `(...)`, `\lvert...\rvert`, and unambiguous `|...|`.
    Rejects ambiguous bars (empty, unclosed, nested raw `|`, adjacent `|...||...|`,
    and post-operand `x |y|`) by returning `none`. -/
def parseTexAux (fuel : Nat) (lhsOpt : Option CoreExpr) (toks : List TexTok) :
    Option (CoreExpr × List TexTok) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      match lhsOpt with
      | none =>
          match toks with
          | .tInt n :: rest => parseTexAux fuel' (some (.lit n)) rest
          | .tVar x :: rest => parseTexAux fuel' (some (.var x)) rest
          | .tMinus :: rest =>
              match parseTexAux fuel' none rest with
              | some (e, rem) => parseTexAux fuel' (some (.neg e)) rem
              | none => none
          | .tLParen :: rest =>
              match splitParen 0 [] rest with
              | none => none
              | some (inner, rem) =>
                  if inner.isEmpty then none
                  else
                    match parseTexAux fuel' none inner with
                    | some (e, []) => parseTexAux fuel' (some e) rem
                    | _ => none
          | .tLVert :: rest =>
              match splitLVert 0 [] rest with
              | none => none
              | some (inner, rem) =>
                  if inner.isEmpty then none
                  else
                    match parseTexAux fuel' none inner with
                    | some (e, []) => parseTexAux fuel' (some (.abs e)) rem
                    | _ => none
          | .tBar :: rest =>
              match splitRawBar 0 [] rest with
              | none => none
              | some (inner, rem) =>
                  match parseTexAux fuel' none inner with
                  | some (e, []) => parseTexAux fuel' (some (.abs e)) rem
                  | _ => none
          | _ => none
      | some lhs =>
          match toks with
          | .tMul :: .tInt n :: r => parseTexAux fuel' (some (.mul lhs (.lit n))) r
          | .tMul :: .tVar x :: r => parseTexAux fuel' (some (.mul lhs (.var x))) r
          | .tMul :: r =>
              match parseTexAux fuel' none r with
              | some (rhs, r2) => parseTexAux fuel' (some (.mul lhs rhs)) r2
              | none => none
          | .tPlus :: r =>
              match parseTexAux fuel' none r with
              | some (rhs, r2) => parseTexAux fuel' (some (.add lhs rhs)) r2
              | none => none
          | .tMinus :: r =>
              match parseTexAux fuel' none r with
              | some (rhs, r2) => parseTexAux fuel' (some (.sub lhs rhs)) r2
              | none => none
          | .tBar :: _ => none
          | .tRVert :: _ => none
          | .tRParen :: _ => none
          | _ => some (lhs, toks)

def parseTexExpr (toks : List TexTok) : Option CoreExpr :=
  match parseTexAux (toks.length + 2) none toks with
  | some (e, []) => some e
  | _ => none

theorem parseTexExpr_abs_diff_sound :
    parseTexExpr [.tBar, .tVar "a", .tMinus, .tVar "b", .tBar] =
      some (.abs (.sub (.var "a") (.var "b"))) := by
  decide

theorem parseTexExpr_abs_diff_nonneg (vEnv : String → Int) :
    match parseTexExpr [.tBar, .tVar "a", .tMinus, .tVar "b", .tBar] with
    | some e => 0 ≤ evalExpr vEnv e
    | none => False := by
  rw [parseTexExpr_abs_diff_sound]
  exact absInt_nonneg (vEnv "a" - vEnv "b")

theorem parseTexExpr_rejects_empty_bar :
    parseTexExpr [.tBar, .tBar] = none := by
  decide

theorem parseTexExpr_rejects_unclosed_bar :
    parseTexExpr [.tBar, .tVar "a"] = none := by
  decide

theorem parseTexExpr_rejects_nested_raw_bar :
    parseTexExpr [.tBar, .tVar "a", .tPlus, .tBar, .tVar "b", .tBar, .tBar] = none := by
  decide

theorem parseTexExpr_rejects_adjacent_bars :
    parseTexExpr [.tBar, .tVar "a", .tBar, .tBar, .tVar "b", .tBar] = none := by
  decide

theorem parseTexExpr_rejects_post_operand_bar :
    parseTexExpr [.tVar "x", .tBar, .tVar "y", .tBar] = none := by
  decide

theorem parseTexExpr_explicit_lvert_nested_sound :
    parseTexExpr [.tLVert, .tVar "a", .tPlus, .tLVert, .tVar "b", .tRVert, .tRVert] =
      some (.abs (.add (.var "a") (.abs (.var "b")))) := by
  decide

theorem tex_rel_ge_normalizes_to_le (vEnv : String → Int) (pEnv : String → Prop) (l r : CoreExpr) :
    evalProp vEnv pEnv (normalizeRel (.cmp (lowerTexRelTok .rGe) l r)) ↔
      evalProp vEnv pEnv (.cmp .le r l) := by
  simp [lowerTexRelTok, normalizeRel, evalProp, evalCmp]

-- ============================================================================
-- Section 3: Hygienic Anonymous `Since` Desugaring
-- ============================================================================

/-- Maximum string length in a reserved-identifier list. -/
def maxStrLen : List String → Nat
  | [] => 0
  | s :: rest => max s.length (maxStrLen rest)

theorem le_maxStrLen_of_mem {s : String} {xs : List String} (h : s ∈ xs) :
    s.length ≤ maxStrLen xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
      simp only [List.mem_cons] at h
      simp only [maxStrLen]
      rcases h with rfl | hmem
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

/-- Guaranteed-fresh fallback identifier strictly longer than every string in `reserved`. -/
def freshFallbackName (reserved : List String) : String :=
  String.ofList (List.replicate (maxStrLen reserved + 1) 'x')

theorem freshFallbackName_not_mem (reserved : List String) :
    freshFallbackName reserved ∉ reserved := by
  intro hmem
  have hle : (freshFallbackName reserved).length ≤ maxStrLen reserved :=
    le_maxStrLen_of_mem hmem
  have hlen : (freshFallbackName reserved).length = maxStrLen reserved + 1 := by
    simp [freshFallbackName]
  omega

/-- Deterministic hygienic fresh-name generator matching `discourse_frontend.py`:
    tries `"h_since_" ++ toString k` for `k, k+1, ...` up to `reserved.length + 1` steps,
    returning the first unused identifier (with a provably-fresh length fallback). -/
def freshSinceNameAux (reserved : List String) : Nat → Nat → String × Nat
  | 0, k => (freshFallbackName reserved, k + 1)
  | fuel + 1, k =>
      let cand := "h_since_" ++ toString k
      if cand ∈ reserved then
        freshSinceNameAux reserved fuel (k + 1)
      else
        (cand, k + 1)

def freshSinceName (reserved : List String) (counter : Nat) : String × Nat :=
  freshSinceNameAux reserved (reserved.length + 1) counter

theorem freshSinceNameAux_not_mem (reserved : List String) (fuel k : Nat) :
    (freshSinceNameAux reserved fuel k).1 ∉ reserved := by
  induction fuel generalizing k with
  | zero => exact freshFallbackName_not_mem reserved
  | succ f ih =>
      simp only [freshSinceNameAux]
      split
      · exact ih (k + 1)
      · assumption

theorem freshSinceName_not_mem (reserved : List String) (counter : Nat) :
    (freshSinceName reserved counter).1 ∉ reserved :=
  freshSinceNameAux_not_mem reserved (reserved.length + 1) counter

/-- Surface proof steps prior to anonymous-`Since` desugaring. -/
inductive SurfaceStep where
  | haveNamed (name : String) (deps : List String) (prop : CoreProp)
  | sinceAnon (deps : List String) (prop : CoreProp)
  deriving Repr, DecidableEq

/-- Desugared Core proof steps (every step has an explicit name). -/
structure CoreStep where
  name : String
  deps : List String
  prop : CoreProp
  deriving Repr, DecidableEq

/-- Hygienically desugar a list of surface proof steps, preserving explicit names
    and assigning fresh non-colliding names to anonymous `Since` steps. -/
def desugarStepsAux (reserved : List String) (counter : Nat) :
    List SurfaceStep → List CoreStep × List String × Nat
  | [] => ([], reserved, counter)
  | .haveNamed nm deps p :: rest =>
      let (restCore, res', c') := desugarStepsAux (nm :: reserved) counter rest
      ({ name := nm, deps := deps, prop := p } :: restCore, res', c')
  | .sinceAnon deps p :: rest =>
      let (freshNm, c1) := freshSinceName reserved counter
      let (restCore, res', c2) := desugarStepsAux (freshNm :: reserved) c1 rest
      ({ name := freshNm, deps := deps, prop := p } :: restCore, res', c2)

def desugarSteps (reserved : List String) (steps : List SurfaceStep) : List CoreStep :=
  (desugarStepsAux reserved 1 steps).1

theorem desugarSteps_length (reserved : List String) (steps : List SurfaceStep) :
    (desugarSteps reserved steps).length = steps.length := by
  unfold desugarSteps
  suffices ∀ res c, (desugarStepsAux res c steps).1.length = steps.length from this reserved 1
  induction steps with
  | nil => intro res c; rfl
  | cons s ss ih =>
      intro res c
      cases s with
      | haveNamed nm deps p =>
          simp [desugarStepsAux, ih]
      | sinceAnon deps p =>
          simp [desugarStepsAux, ih]

theorem desugarSteps_preserves_props (reserved : List String) (steps : List SurfaceStep) :
    (desugarSteps reserved steps).map (·.prop) =
      steps.map (fun s => match s with | .haveNamed _ _ p => p | .sinceAnon _ p => p) := by
  unfold desugarSteps
  suffices ∀ res c, (desugarStepsAux res c steps).1.map (·.prop) =
      steps.map (fun s => match s with | .haveNamed _ _ p => p | .sinceAnon _ p => p) from this reserved 1
  induction steps with
  | nil => intro res c; rfl
  | cons s ss ih =>
      intro res c
      cases s with
      | haveNamed nm deps p =>
          simp [desugarStepsAux, ih]
      | sinceAnon deps p =>
          simp [desugarStepsAux, ih]

theorem desugarSteps_preserves_explicit_names (reserved : List String) (steps : List SurfaceStep)
    (hNoAnon : ∀ s ∈ steps, ∀ deps p, s ≠ .sinceAnon deps p) :
    (desugarSteps reserved steps).map (·.name) =
      steps.map (fun s => match s with | .haveNamed nm _ _ => nm | .sinceAnon _ _ => "") := by
  unfold desugarSteps
  suffices ∀ res c, (desugarStepsAux res c steps).1.map (·.name) =
      steps.map (fun s => match s with | .haveNamed nm _ _ => nm | .sinceAnon _ _ => "") from this reserved 1
  induction steps with
  | nil => intro res c; rfl
  | cons s ss ih =>
      intro res c
      cases s with
      | haveNamed nm deps p =>
          have hss : ∀ s' ∈ ss, ∀ d q, s' ≠ .sinceAnon d q :=
            fun s' hs' => hNoAnon s' (List.mem_cons_of_mem _ hs')
          simp [desugarStepsAux, ih hss]
      | sinceAnon deps p =>
          exact absurd rfl (hNoAnon (.sinceAnon deps p) List.mem_cons_self deps p)

/-- Helper: every generated name for an anonymous `Since` step avoids the reserved set. -/
theorem desugarSteps_anon_names_fresh (reserved : List String) (steps : List SurfaceStep) :
    ∀ c, ∀ idx (h1 : idx < steps.length) (h2 : idx < (desugarStepsAux reserved c steps).1.length),
      (∃ d p, steps[idx] = .sinceAnon d p) →
      (desugarStepsAux reserved c steps).1[idx].name ∉ reserved := by
  induction steps generalizing reserved with
  | nil =>
      intro c idx h1
      cases h1
  | cons s ss ih =>
      intro c idx h1 h2 hanon
      cases idx with
      | zero =>
          rcases hanon with ⟨d, p, hs⟩
          simp only [List.getElem_cons_zero] at hs
          subst hs
          simp only [desugarStepsAux, List.getElem_cons_zero]
          exact freshSinceName_not_mem reserved c
      | succ j =>
          cases s with
          | haveNamed nm deps p =>
              simp only [desugarStepsAux, List.getElem_cons_succ]
              have hrec := ih (nm :: reserved) c j (Nat.lt_of_succ_lt_succ h1) (by
                simpa [desugarStepsAux] using h2) (by
                simpa [List.getElem_cons_succ] using hanon)
              intro hmem
              exact hrec (List.mem_cons_of_mem nm hmem)
          | sinceAnon deps p =>
              simp only [desugarStepsAux, List.getElem_cons_succ]
              let fnm := (freshSinceName reserved c).1
              let c1 := (freshSinceName reserved c).2
              have hrec := ih (fnm :: reserved) c1 j (Nat.lt_of_succ_lt_succ h1) (by
                simpa [desugarStepsAux] using h2) (by
                simpa [List.getElem_cons_succ] using hanon)
              intro hmem
              exact hrec (List.mem_cons_of_mem fnm hmem)

/-- Denotational proof-block validity: starting from semantic context `ctx : List CoreProp`,
    every step's proposition follows semantically from `ctx`, extending `ctx` for subsequent steps,
    and the final context semantically entails `goal`. -/
def ValidStepProps (vEnv : String → Int) (pEnv : String → Prop)
    (ctx : List CoreProp) (props : List CoreProp) (goal : CoreProp) : Prop :=
  match props with
  | [] => (∀ h ∈ ctx, evalProp vEnv pEnv h) → evalProp vEnv pEnv goal
  | p :: ps =>
      ((∀ h ∈ ctx, evalProp vEnv pEnv h) → evalProp vEnv pEnv p) ∧
      ValidStepProps vEnv pEnv (p :: ctx) ps goal

/-- Exact bidirectional semantic equivalence of hygienic anonymous-`Since` desugaring:
    desugaring preserves proof-block validity identically in every valuation. -/
theorem desugarSteps_preserves_proof_semantics
    (vEnv : String → Int) (pEnv : String → Prop)
    (reserved : List String) (ctx : List CoreProp)
    (steps : List SurfaceStep) (goal : CoreProp) :
    ValidStepProps vEnv pEnv ctx ((desugarSteps reserved steps).map (·.prop)) goal ↔
    ValidStepProps vEnv pEnv ctx
      (steps.map (fun s => match s with | .haveNamed _ _ p => p | .sinceAnon _ p => p)) goal := by
  rw [desugarSteps_preserves_props]

-- ============================================================================
-- Section 4: Executable Python / TeX / Experimental Discourse → Core IR → Target
-- ============================================================================

/-- Justification rule in the executable Core IR fragment. -/
inductive CoreRule where
  | exactHyp (name : String)          -- directly matches an assumption or prior step in scope
  | absNonneg (e : CoreExpr)          -- `0 ≤ |e|` or `|e| ≥ 0`
  | intParityChain (a b c : String)   -- `2a ≤ b + 1 ∧ b ≤ 2c - 3 → a ≤ c - 1`
  | modusPonens (hImp hArg : String)  -- from `P → Q` and `P`, deduce `Q`
  deriving Repr, DecidableEq

structure CheckedStep where
  name : String
  deps : List String
  prop : CoreProp
  rule : CoreRule
  deriving Repr, DecidableEq

/-- Shared executable Core IR for a single theorem. -/
structure CoreTheorem where
  name : String
  assumptions : List (String × CoreProp)
  steps : List CheckedStep
  goal : CoreProp
  deriving Repr, DecidableEq

/-- Full implication statement of a `CoreTheorem`: `A₁ → A₂ → ... → Aₙ → goal`. -/
def coreStatement : List (String × CoreProp) → CoreProp → CoreProp
  | [], g => g
  | (_, a) :: rest, g => .pImp a (coreStatement rest g)

def CoreTheorem.statement (t : CoreTheorem) : CoreProp :=
  coreStatement t.assumptions t.goal

def lookupHyp (ctx : List (String × CoreProp)) (nm : String) : Option CoreProp :=
  (ctx.find? (fun p => p.1 == nm)).map Prod.snd

theorem lookupHyp_mem {ctx : List (String × CoreProp)} {nm : String} {P : CoreProp}
    (h : lookupHyp ctx nm = some P) : (nm, P) ∈ ctx := by
  unfold lookupHyp at h
  cases hfind : ctx.find? (fun p => p.1 == nm) with
  | none => simp [hfind] at h
  | some pair =>
      simp [hfind] at h
      have hmem := List.mem_of_find?_eq_some hfind
      have heq := List.find?_some hfind
      simp only [beq_iff_eq] at heq
      cases pair with
      | mk k v =>
          simp only at heq h
          subst heq; subst h
          exact hmem

/-- Executable soundness-verified checker for a single `CoreRule` against lexical context `ctx`. -/
def checkRule (ctx : List (String × CoreProp)) (prop : CoreProp) : CoreRule → Bool
  | .exactHyp nm =>
      match lookupHyp ctx nm with
      | some p => normalizeRel p == normalizeRel prop
      | none => false
  | .absNonneg e =>
      normalizeRel prop == .cmp .le (.lit 0) (.abs e)
  | .intParityChain a b c =>
      let h1 := CoreProp.cmp .le (.mul (.lit 2) (.var a)) (.add (.var b) (.lit 1))
      let h2 := CoreProp.cmp .le (.var b) (.sub (.mul (.lit 2) (.var c)) (.lit 3))
      let concl := CoreProp.cmp .le (.var a) (.sub (.var c) (.lit 1))
      (normalizeRel prop == concl) &&
      ctx.any (fun p => normalizeRel p.2 == h1) &&
      ctx.any (fun p => normalizeRel p.2 == h2)
  | .modusPonens hImp hArg =>
      match lookupHyp ctx hImp, lookupHyp ctx hArg with
      | some (.pImp p q), some p' => (normalizeRel p == normalizeRel p') && (normalizeRel q == normalizeRel prop)
      | _, _ => false

theorem checkRule_sound (vEnv : String → Int) (pEnv : String → Prop)
    (ctx : List (String × CoreProp)) (prop : CoreProp) (rule : CoreRule)
    (hctx : ∀ entry ∈ ctx, evalProp vEnv pEnv entry.2)
    (hok : checkRule ctx prop rule = true) :
    evalProp vEnv pEnv prop := by
  cases rule with
  | exactHyp nm =>
      simp only [checkRule] at hok
      cases hl : lookupHyp ctx nm with
      | none => simp [hl] at hok
      | some p =>
          simp [hl] at hok
          have hmem := lookupHyp_mem hl
          have hp : evalProp vEnv pEnv p := hctx (nm, p) hmem
          have hnorm : evalProp vEnv pEnv (normalizeRel p) := (normalizeRel_preserves_semantics vEnv pEnv p).2 hp
          rw [hok] at hnorm
          exact (normalizeRel_preserves_semantics vEnv pEnv prop).1 hnorm
  | absNonneg e =>
      simp only [checkRule, beq_iff_eq] at hok
      have hnorm : evalProp vEnv pEnv (normalizeRel prop) := by
        rw [hok]
        simp [evalProp, evalCmp, evalExpr]
        exact absInt_nonneg (evalExpr vEnv e)
      exact (normalizeRel_preserves_semantics vEnv pEnv prop).1 hnorm
  | intParityChain a b c =>
      simp only [checkRule, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hok
      rcases hok with ⟨⟨hconcl, ⟨e1, he1mem, he1eq⟩⟩, ⟨e2, he2mem, he2eq⟩⟩
      have h1_eval : evalProp vEnv pEnv (normalizeRel e1.2) :=
        (normalizeRel_preserves_semantics vEnv pEnv e1.2).2 (hctx e1 he1mem)
      have h2_eval : evalProp vEnv pEnv (normalizeRel e2.2) :=
        (normalizeRel_preserves_semantics vEnv pEnv e2.2).2 (hctx e2 he2mem)
      rw [he1eq] at h1_eval
      rw [he2eq] at h2_eval
      simp only [evalProp, evalCmp, evalExpr] at h1_eval h2_eval
      have hgoal_norm : evalProp vEnv pEnv (normalizeRel prop) := by
        rw [hconcl]
        simp only [evalProp, evalCmp, evalExpr]
        omega
      exact (normalizeRel_preserves_semantics vEnv pEnv prop).1 hgoal_norm
  | modusPonens hImp hArg =>
      simp only [checkRule] at hok
      cases hl1 : lookupHyp ctx hImp with
      | none => simp [hl1] at hok
      | some impP =>
          cases impP with
          | pImp p q =>
              cases hl2 : lookupHyp ctx hArg with
              | none => simp [hl1, hl2] at hok
              | some p' =>
                  simp only [hl1, hl2, Bool.and_eq_true, beq_iff_eq] at hok
                  rcases hok with ⟨hp_eq, hq_eq⟩
                  have himp_sem : evalProp vEnv pEnv p → evalProp vEnv pEnv q :=
                    hctx (hImp, .pImp p q) (lookupHyp_mem hl1)
                  have hp'_sem : evalProp vEnv pEnv p' :=
                    hctx (hArg, p') (lookupHyp_mem hl2)
                  have hp_norm : evalProp vEnv pEnv (normalizeRel p) := by
                    rw [hp_eq]
                    exact (normalizeRel_preserves_semantics vEnv pEnv p').2 hp'_sem
                  have hp_sem : evalProp vEnv pEnv p :=
                    (normalizeRel_preserves_semantics vEnv pEnv p).1 hp_norm
                  have hq_sem : evalProp vEnv pEnv q := himp_sem hp_sem
                  have hq_norm : evalProp vEnv pEnv (normalizeRel prop) := by
                    rw [← hq_eq]
                    exact (normalizeRel_preserves_semantics vEnv pEnv q).2 hq_sem
                  exact (normalizeRel_preserves_semantics vEnv pEnv prop).1 hq_norm
          | _ => simp [hl1] at hok

/-- Check all declared dependencies exist in lexical scope, every step rule is sound,
    and the goal is entailed by the final context. -/
def checkSteps (ctx : List (String × CoreProp)) : List CheckedStep → CoreProp → Bool
  | [], goal =>
      ctx.any (fun entry => normalizeRel entry.2 == normalizeRel goal)
  | st :: rest, goal =>
      let depsOk := st.deps.all (fun d => (lookupHyp ctx d).isSome)
      let ruleOk := checkRule ctx st.prop st.rule
      depsOk && ruleOk && checkSteps ((st.name, st.prop) :: ctx) rest goal

theorem checkSteps_sound (vEnv : String → Int) (pEnv : String → Prop)
    (ctx : List (String × CoreProp)) (steps : List CheckedStep) (goal : CoreProp)
    (hctx : ∀ entry ∈ ctx, evalProp vEnv pEnv entry.2)
    (hok : checkSteps ctx steps goal = true) :
    evalProp vEnv pEnv goal := by
  induction steps generalizing ctx with
  | nil =>
      simp only [checkSteps, List.any_eq_true, beq_iff_eq] at hok
      rcases hok with ⟨entry, hmem, heq⟩
      have he : evalProp vEnv pEnv (normalizeRel entry.2) :=
        (normalizeRel_preserves_semantics vEnv pEnv entry.2).2 (hctx entry hmem)
      rw [heq] at he
      exact (normalizeRel_preserves_semantics vEnv pEnv goal).1 he
  | cons st rest ih =>
      simp only [checkSteps, Bool.and_eq_true] at hok
      rcases hok with ⟨⟨_, hrule⟩, hrest⟩
      have hst : evalProp vEnv pEnv st.prop :=
        checkRule_sound vEnv pEnv ctx st.prop st.rule hctx hrule
      apply ih ((st.name, st.prop) :: ctx)
      · intro entry hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hprev
        · exact hst
        · exact hctx entry hprev
      · exact hrest

def checkCoreTheorem (t : CoreTheorem) : Bool :=
  checkSteps t.assumptions t.steps t.goal

private theorem coreStatement_sound (vEnv : String → Int) (pEnv : String → Prop)
    (assms : List (String × CoreProp)) (goal : CoreProp)
    (h : (∀ entry ∈ assms, evalProp vEnv pEnv entry.2) → evalProp vEnv pEnv goal) :
    evalProp vEnv pEnv (coreStatement assms goal) := by
  induction assms with
  | nil =>
      exact h (fun _ hm => by cases hm)
  | cons a rest ih =>
      simp only [coreStatement, evalProp]
      intro ha
      apply ih
      intro hrest
      apply h
      intro entry hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · exact ha
      · exact hrest entry htail

/-- End-to-end executable Core IR soundness: any theorem accepted by `checkCoreTheorem`
    is semantically valid in every integer/propositional valuation. -/
theorem checkCoreTheorem_sound (t : CoreTheorem) (hok : checkCoreTheorem t = true)
    (vEnv : String → Int) (pEnv : String → Prop) :
    evalProp vEnv pEnv t.statement := by
  unfold CoreTheorem.statement
  apply coreStatement_sound
  intro hassms
  exact checkSteps_sound vEnv pEnv t.assumptions t.steps t.goal hassms hok

-- Concrete Lean-fragment target emitted from Core IR
structure LeanTarget where
  declName : String
  targetProp : CoreProp
  deriving Repr, DecidableEq

def emitLeanTarget (t : CoreTheorem) : LeanTarget :=
  { declName := "MorphGenerated." ++ t.name, targetProp := t.statement }

theorem emitLeanTarget_preserves_statement (t : CoreTheorem) :
    (emitLeanTarget t).targetProp = t.statement := rfl

-- Surface Frontend 1: Restricted Python (`with assume(...) as h:`, `have`, `return h`)
inductive PyStmt where
  | withAssume (name : String) (hyp : CoreProp) (body : List PyStmt)
  | haveStep (name : String) (deps : List String) (prop : CoreProp) (rule : CoreRule)
  | returnHyp (name : String)
  deriving Repr

structure PyTheorem where
  name : String
  goal : CoreProp
  body : List PyStmt
  deriving Repr

def lowerPyBody (fuel : Nat) (goal : CoreProp)
    (assms : List (String × CoreProp)) (steps : List CheckedStep)
    (body : List PyStmt) : Option (List (String × CoreProp) × List CheckedStep) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      match body with
      | [] => some (assms.reverse, steps.reverse)
      | .withAssume nm hyp inner :: [] =>
          lowerPyBody fuel' goal ((nm, hyp) :: assms) steps inner
      | .haveStep nm deps prop rule :: rest =>
          lowerPyBody fuel' goal assms ({ name := nm, deps := deps, prop := prop, rule := rule } :: steps) rest
      | .returnHyp nm :: [] =>
          let retStep : CheckedStep := { name := "_ret", deps := [nm], prop := goal, rule := .exactHyp nm }
          some (assms.reverse, (retStep :: steps).reverse)
      | _ => none  -- fail closed on malformed statement after return or non-tail assume

def lowerPython (py : PyTheorem) : Option CoreTheorem :=
  match lowerPyBody 64 py.goal [] [] py.body with
  | none => none
  | some (assms, steps) =>
      some { name := py.name, assumptions := assms, steps := steps, goal := py.goal }

theorem python_lowering_preserves_goal (py : PyTheorem) (core : CoreTheorem)
    (hl : lowerPython py = some core) :
    core.goal = py.goal := by
  unfold lowerPython at hl
  cases h : lowerPyBody 64 py.goal [] [] py.body with
  | none => simp [h] at hl
  | some pair =>
      simp [h] at hl
      rw [← hl]

theorem python_pipeline_sound (py : PyTheorem) (core : CoreTheorem)
    (hl : lowerPython py = some core)
    (hc : checkCoreTheorem core = true)
    (vEnv : String → Int) (pEnv : String → Prop) :
    evalProp vEnv pEnv (coreStatement core.assumptions py.goal) := by
  have hg := python_lowering_preserves_goal py core hl
  rw [← hg]
  exact checkCoreTheorem_sound core hc vEnv pEnv

-- Surface Frontend 2: Mathematical TeX (`\begin{theorem}`, `Have`, named/anon `Since`, `|e|`, `QED`)
structure TexStep where
  surface : SurfaceStep
  rule : CoreRule
  deriving Repr, DecidableEq

structure TexTheorem where
  name : String
  assumptions : List (String × CoreProp)
  steps : List TexStep
  goal : CoreProp
  deriving Repr, DecidableEq

def lowerTexStepsAux (reserved : List String) (counter : Nat) :
    List TexStep → List CheckedStep
  | [] => []
  | st :: rest =>
      match st.surface with
      | .haveNamed nm deps p =>
          { name := nm, deps := deps, prop := normalizeRel p, rule := st.rule } ::
            lowerTexStepsAux (nm :: reserved) counter rest
      | .sinceAnon deps p =>
          let (fnm, c1) := freshSinceName reserved counter
          { name := fnm, deps := deps, prop := normalizeRel p, rule := st.rule } ::
            lowerTexStepsAux (fnm :: reserved) c1 rest

def lowerTex (tex : TexTheorem) : CoreTheorem :=
  let reserved := tex.assumptions.map Prod.fst
  { name := tex.name
    assumptions := tex.assumptions.map (fun p => (p.1, normalizeRel p.2))
    steps := lowerTexStepsAux reserved 1 tex.steps
    goal := normalizeRel tex.goal }

private theorem coreStatement_normalizeRel (vEnv : String → Int) (pEnv : String → Prop)
    (assms : List (String × CoreProp)) (goal : CoreProp) :
    evalProp vEnv pEnv (coreStatement (assms.map (fun p => (p.1, normalizeRel p.2))) (normalizeRel goal)) ↔
    evalProp vEnv pEnv (coreStatement assms goal) := by
  induction assms with
  | nil => exact normalizeRel_preserves_semantics vEnv pEnv goal
  | cons a rest ih =>
      simp only [List.map_cons, coreStatement, evalProp]
      rw [normalizeRel_preserves_semantics, ih]

theorem tex_lowering_preserves_statement_semantics (tex : TexTheorem)
    (vEnv : String → Int) (pEnv : String → Prop) :
    evalProp vEnv pEnv (lowerTex tex).statement ↔
    evalProp vEnv pEnv (coreStatement tex.assumptions tex.goal) := by
  unfold lowerTex CoreTheorem.statement
  exact coreStatement_normalizeRel vEnv pEnv tex.assumptions tex.goal

theorem tex_pipeline_sound (tex : TexTheorem)
    (hc : checkCoreTheorem (lowerTex tex) = true)
    (vEnv : String → Int) (pEnv : String → Prop) :
    evalProp vEnv pEnv (coreStatement tex.assumptions tex.goal) := by
  have h := checkCoreTheorem_sound (lowerTex tex) hc vEnv pEnv
  exact (tex_lowering_preserves_statement_semantics tex vEnv pEnv).1 h

-- Surface Frontend 3: Experimental Controlled Discourse (`Assume`, `Have`, `Since`, `Goal`, `Therefore`)
structure DiscourseTheorem where
  name : String
  assumptions : List (String × CoreProp)
  steps : List TexStep
  goal : CoreProp
  deriving Repr, DecidableEq

def lowerDiscourse (disc : DiscourseTheorem) : CoreTheorem :=
  let reserved := disc.assumptions.map Prod.fst
  { name := disc.name
    assumptions := disc.assumptions.map (fun p => (p.1, normalizeRel p.2))
    steps := lowerTexStepsAux reserved 1 disc.steps
    goal := normalizeRel disc.goal }

theorem discourse_pipeline_sound (disc : DiscourseTheorem)
    (hc : checkCoreTheorem (lowerDiscourse disc) = true)
    (vEnv : String → Int) (pEnv : String → Prop) :
    evalProp vEnv pEnv (coreStatement disc.assumptions disc.goal) := by
  have h := checkCoreTheorem_sound (lowerDiscourse disc) hc vEnv pEnv
  unfold lowerDiscourse CoreTheorem.statement at h
  exact (coreStatement_normalizeRel vEnv pEnv disc.assumptions disc.goal).1 h

/-- Frontend equivalence on shared Core IR: distinct surface frontends lowering to the same
    Core theorem emit identical Lean targets with identical denotational semantics. -/
theorem frontend_equivalence_on_shared_core
    (c₁ c₂ : CoreTheorem) (heq : c₁ = c₂)
    (vEnv : String → Int) (pEnv : String → Prop) :
    emitLeanTarget c₁ = emitLeanTarget c₂ ∧
    (evalProp vEnv pEnv (emitLeanTarget c₁).targetProp ↔
     evalProp vEnv pEnv (emitLeanTarget c₂).targetProp) := by
  subst heq
  exact ⟨rfl, Iff.rfl⟩

-- ============================================================================
-- Non-Vacuity Witnesses (Concrete Positive Acceptances + False Rejection)
-- ============================================================================

def samplePyScopedImp : PyTheorem :=
  { name := "scoped_imp"
    goal := .pVar "p"
    body := [
      .withAssume "hp" (.pVar "p") [
        .withAssume "hq" (.pVar "q") [
          .returnHyp "hp"
        ]
      ]
    ] }

theorem nonvacuous_python_scoped_imp :
    ∃ core, lowerPython samplePyScopedImp = some core ∧ checkCoreTheorem core = true := by
  refine ⟨{ name := "scoped_imp"
            assumptions := [("hp", .pVar "p"), ("hq", .pVar "q")]
            steps := [{ name := "_ret", deps := ["hp"], prop := .pVar "p", rule := .exactHyp "hp" }]
            goal := .pVar "p" }, ?_, ?_⟩ <;> decide

def sampleTexT43AnonSince : TexTheorem :=
  { name := "T43_anon_since"
    assumptions := [
      ("h1", .cmp .le (.mul (.lit 2) (.var "a")) (.add (.var "b") (.lit 1))),
      ("h2", .cmp .le (.var "b") (.sub (.mul (.lit 2) (.var "c")) (.lit 3)))
    ]
    steps := [
      { surface := .sinceAnon ["h1"] (.cmp .le (.mul (.lit 2) (.var "a")) (.add (.var "b") (.lit 1)))
        rule := .exactHyp "h1" },
      { surface := .sinceAnon ["h1", "h2"] (.cmp .le (.var "a") (.sub (.var "c") (.lit 1)))
        rule := .intParityChain "a" "b" "c" }
    ]
    goal := .cmp .le (.var "a") (.sub (.var "c") (.lit 1)) }

theorem nonvacuous_tex_anon_since_T43 :
    checkCoreTheorem (lowerTex sampleTexT43AnonSince) = true := by
  decide

def sampleTexAbsNonneg : TexTheorem :=
  { name := "abs_diff_nonneg"
    assumptions := []
    steps := [
      { surface := .haveNamed "habs" [] (.cmp .ge (.abs (.sub (.var "a") (.var "b"))) (.lit 0))
        rule := .absNonneg (.sub (.var "a") (.var "b")) }
    ]
    goal := .cmp .ge (.abs (.sub (.var "a") (.var "b"))) (.lit 0) }

theorem nonvacuous_tex_abs_nonneg :
    checkCoreTheorem (lowerTex sampleTexAbsNonneg) = true := by
  decide

def sampleDiscourseScoped : DiscourseTheorem :=
  { name := "discourse_mp"
    assumptions := [("hp", .pVar "p"), ("hpq", .pImp (.pVar "p") (.pVar "q"))]
    steps := [
      { surface := .sinceAnon ["hp", "hpq"] (.pVar "q")
        rule := .modusPonens "hpq" "hp" }
    ]
    goal := .pVar "q" }

theorem nonvacuous_discourse_scoped :
    checkCoreTheorem (lowerDiscourse sampleDiscourseScoped) = true := by
  decide

/-- False negative control `NEG_02` (`2a ≤ b+1 → b ≤ 2c-1 → a ≤ c-1`):
    both rejected by `checkCoreTheorem` AND proved semantically false at `(a=1, b=1, c=1)`. -/
def sampleNeg02False : TexTheorem :=
  { name := "NEG_02_false"
    assumptions := [
      ("h1", .cmp .le (.mul (.lit 2) (.var "a")) (.add (.var "b") (.lit 1))),
      ("h2", .cmp .le (.var "b") (.sub (.mul (.lit 2) (.var "c")) (.lit 1)))
    ]
    steps := [
      { surface := .haveNamed "h3" ["h1", "h2"] (.cmp .le (.var "a") (.sub (.var "c") (.lit 1)))
        rule := .intParityChain "a" "b" "c" }
    ]
    goal := .cmp .le (.var "a") (.sub (.var "c") (.lit 1)) }

theorem nonvacuous_rejects_false_neg02 :
    checkCoreTheorem (lowerTex sampleNeg02False) = false := by
  decide

theorem sampleNeg02_semantically_false :
    ∃ vEnv pEnv, ¬ evalProp vEnv pEnv (coreStatement sampleNeg02False.assumptions sampleNeg02False.goal) := by
  refine ⟨fun _ => 1, fun _ => True, ?_⟩
  simp [sampleNeg02False, coreStatement, evalProp, evalCmp, evalExpr]

-- ============================================================================
-- Section 5: Non-Tautological Certificate Boundary & Counterexample Separations
-- ============================================================================

/-- Explicit model of MORPH's 5-stage pipeline certificate boundary.
    Separates syntactic/IR checks from actual kernel verification of `verifiedProp`,
    axiom cleanliness, and semantic equivalence to `targetProp`. -/
structure PipelineCertificate where
  targetProp : CoreProp
  verifiedProp : CoreProp
  parseOk : Bool
  irSyntacticOk : Bool
  kernelAccepted : Bool
  axiomsClean : Bool
  deriving Repr, DecidableEq

/-- Kernel trust assumption (explicitly parameterized, never baked in as an axiom):
    a clean kernel acceptance implies semantic validity of `verifiedProp` (NOT `targetProp`!). -/
def KernelSoundModel (cert : PipelineCertificate) : Prop :=
  cert.kernelAccepted = true → cert.axiomsClean = true →
    ∀ vEnv pEnv, evalProp vEnv pEnv cert.verifiedProp

/-- Statement equivalence obligation (must be established independently of kernel acceptance). -/
def StatementEquiv (cert : PipelineCertificate) : Prop :=
  ∀ vEnv pEnv, evalProp vEnv pEnv cert.verifiedProp ↔ evalProp vEnv pEnv cert.targetProp

/-- Positive certificate boundary theorem:
    clean kernel verification + independent statement equivalence jointly imply
    semantic validity of the user's `targetProp` in every valuation. -/
theorem certificate_boundary_sound (cert : PipelineCertificate)
    (hKernelSound : KernelSoundModel cert)
    (hAcc : cert.kernelAccepted = true)
    (hClean : cert.axiomsClean = true)
    (hStmt : StatementEquiv cert)
    (vEnv : String → Int) (pEnv : String → Prop) :
    evalProp vEnv pEnv cert.targetProp := by
  have hv : evalProp vEnv pEnv cert.verifiedProp := hKernelSound hAcc hClean vEnv pEnv
  exact (hStmt vEnv pEnv).1 hv

/-- Non-tautology separation 1: syntactic parse + IR checks alone do NOT imply target validity. -/
theorem syntax_and_ir_alone_not_sound :
    ∃ cert : PipelineCertificate,
      cert.parseOk = true ∧
      cert.irSyntacticOk = true ∧
      KernelSoundModel cert ∧
      StatementEquiv cert ∧
      ∃ vEnv pEnv, ¬ evalProp vEnv pEnv cert.targetProp := by
  refine ⟨{ targetProp := .pFalse
            verifiedProp := .pFalse
            parseOk := true
            irSyntacticOk := true
            kernelAccepted := false
            axiomsClean := true }, rfl, rfl, ?_, ?_, ?_⟩
  · intro hacc; cases hacc
  · intro _ _; exact Iff.rfl
  · exact ⟨fun _ => 0, fun _ => True, by simp [evalProp]⟩

/-- Non-tautology separation 2: clean kernel verification of a DRIFTED statement (`True`)
    does NOT imply validity of `targetProp` (`False`) — proving `StatementEquiv` is essential. -/
theorem drifted_statement_cert_not_sound :
    ∃ cert : PipelineCertificate,
      cert.parseOk = true ∧
      cert.irSyntacticOk = true ∧
      cert.kernelAccepted = true ∧
      cert.axiomsClean = true ∧
      KernelSoundModel cert ∧
      ∃ vEnv pEnv, ¬ evalProp vEnv pEnv cert.targetProp := by
  refine ⟨{ targetProp := .pFalse
            verifiedProp := .pTrue
            parseOk := true
            irSyntacticOk := true
            kernelAccepted := true
            axiomsClean := true }, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro _ _ _ _; trivial
  · exact ⟨fun _ => 0, fun _ => True, by simp [evalProp]⟩

/-- Non-tautology separation 3: kernel acceptance with dirty axioms (`sorryAx`, `axiomsClean = false`)
    does NOT imply target validity even when `StatementEquiv` holds. -/
theorem dirty_axiom_cert_not_sound :
    ∃ cert : PipelineCertificate,
      cert.parseOk = true ∧
      cert.irSyntacticOk = true ∧
      cert.kernelAccepted = true ∧
      cert.axiomsClean = false ∧
      KernelSoundModel cert ∧
      StatementEquiv cert ∧
      ∃ vEnv pEnv, ¬ evalProp vEnv pEnv cert.targetProp := by
  refine ⟨{ targetProp := .pFalse
            verifiedProp := .pFalse
            parseOk := true
            irSyntacticOk := true
            kernelAccepted := true
            axiomsClean := false }, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro _ hclean; cases hclean
  · intro _ _; exact Iff.rfl
  · exact ⟨fun _ => 0, fun _ => True, by simp [evalProp]⟩

end MorphExecutableRefinement
