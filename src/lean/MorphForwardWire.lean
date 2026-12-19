import Lean
import MorphExecutableRefinement

/-!
# MorphForwardWire: Production Checked Forward Translation Boundary

Verified Lean 4 executable wire decoder, lowering pipeline, soundness checker,
and Lean 4 source emitter for MORPH's bounded executable forward fragment
(`python`, `tex`, and experimental `discourse`).

## Explicit Trust Boundary
1. **Minimal unverified input boundary**: Production Python serializes raw
   surface tokens/steps directly into compact canonical JSON without reusing
   Python's `ProofIR` or `emit_lean`.
2. **Verified Lean core (`this module` + `MorphExecutableRefinement`)**:
   Lean independently parses the canonical JSON wire, rejects unknown/duplicate
   keys, unsupported types, ambiguous raw `|` bars, and uncheckable steps fail-
   closed, runs verified `parseTexExpr`, `normalizeRel`, hygienic
   `freshSinceName`, and `checkCoreTheorem`, and emits standalone Lean 4 source.
3. **Independent Lean 4 kernel**: The emitted Lean 4 theorem is still checked
   independently by `lake env lean` with exact statement & axiom audits.

Everything outside this certified fragment fails closed (`Except.error`) and
falls back in production with the explicit label
`unverified_python_compiler_kernel_checked`.
-/

namespace Morph.ForwardWire

open Lean
open MorphExecutableRefinement

-- ============================================================================
-- Section 1: Strict Canonical JSON Decoding (Fail-Closed)
-- ============================================================================

def getField (j : Json) (k : String) : Except String Json :=
  j.getObjVal? k

def getStrField (j : Json) (k : String) : Except String String := do
  let v ← getField j k
  v.getStr?

def getIntField (j : Json) (k : String) : Except String Int := do
  let v ← getField j k
  v.getInt?

def getArrField (j : Json) (k : String) : Except String (List Json) := do
  let v ← getField j k
  let arr ← v.getArr?
  pure arr.toList

def checkExactKeys (j : Json) (expected : List String) : Except String Unit := do
  let obj ← j.getObj?
  let keys := obj.toList.map Prod.fst
  if keys != expected then
    throw s!"wire object keys mismatch: expected {expected}, got {keys}"
  pure ()

def decodeTexTok (j : Json) : Except String TexTok := do
  let kind ← getStrField j "k"
  match kind with
  | "int" =>
      checkExactKeys j ["k", "v"]
      pure (.tInt (← getIntField j "v"))
  | "var" =>
      checkExactKeys j ["k", "v"]
      pure (.tVar (← getStrField j "v"))
  | "plus" => checkExactKeys j ["k"]; pure .tPlus
  | "minus" => checkExactKeys j ["k"]; pure .tMinus
  | "mul" => checkExactKeys j ["k"]; pure .tMul
  | "bar" => checkExactKeys j ["k"]; pure .tBar
  | "lvert" => checkExactKeys j ["k"]; pure .tLVert
  | "rvert" => checkExactKeys j ["k"]; pure .tRVert
  | "lparen" => checkExactKeys j ["k"]; pure .tLParen
  | "rparen" => checkExactKeys j ["k"]; pure .tRParen
  | other => throw s!"unsupported TeX token kind: {other}"

def decodeExpr : Nat → Json → Except String CoreExpr
  | 0, _ => throw "expression depth bound exceeded"
  | fuel + 1, j => do
      let kind ← getStrField j "k"
      match kind with
      | "lit" =>
          checkExactKeys j ["k", "v"]
          pure (.lit (← getIntField j "v"))
      | "var" =>
          checkExactKeys j ["k", "v"]
          pure (.var (← getStrField j "v"))
      | "add" =>
          checkExactKeys j ["a", "b", "k"]
          pure (.add (← decodeExpr fuel (← getField j "a")) (← decodeExpr fuel (← getField j "b")))
      | "sub" =>
          checkExactKeys j ["a", "b", "k"]
          pure (.sub (← decodeExpr fuel (← getField j "a")) (← decodeExpr fuel (← getField j "b")))
      | "mul" =>
          checkExactKeys j ["a", "b", "k"]
          pure (.mul (← decodeExpr fuel (← getField j "a")) (← decodeExpr fuel (← getField j "b")))
      | "neg" =>
          checkExactKeys j ["a", "k"]
          pure (.neg (← decodeExpr fuel (← getField j "a")))
      | "abs" =>
          checkExactKeys j ["a", "k"]
          pure (.abs (← decodeExpr fuel (← getField j "a")))
      | "tex_toks" =>
          checkExactKeys j ["k", "toks"]
          let rawToks ← getArrField j "toks"
          let toks ← rawToks.mapM decodeTexTok
          match parseTexExpr toks with
          | some e => pure e
          | none => throw "ambiguous or invalid TeX token expression rejected fail-closed"
      | other => throw s!"unsupported expression kind: {other}"

def decodeCmpOp (s : String) : Except String CmpOp :=
  match s with
  | "eq" => pure .eq
  | "ne" => pure .ne
  | "le" => pure .le
  | "lt" => pure .lt
  | "ge" => pure .ge
  | "gt" => pure .gt
  | other => throw s!"unsupported comparison operator: {other}"

def decodeProp : Nat → Json → Except String CoreProp
  | 0, _ => throw "proposition depth bound exceeded"
  | fuel + 1, j => do
      let kind ← getStrField j "k"
      match kind with
      | "true" => checkExactKeys j ["k"]; pure .pTrue
      | "false" => checkExactKeys j ["k"]; pure .pFalse
      | "pvar" =>
          checkExactKeys j ["k", "v"]
          pure (.pVar (← getStrField j "v"))
      | "cmp" =>
          checkExactKeys j ["k", "l", "op", "r"]
          let op ← decodeCmpOp (← getStrField j "op")
          let l ← decodeExpr fuel (← getField j "l")
          let r ← decodeExpr fuel (← getField j "r")
          pure (.cmp op l r)
      | "and" =>
          checkExactKeys j ["a", "b", "k"]
          pure (.pAnd (← decodeProp fuel (← getField j "a")) (← decodeProp fuel (← getField j "b")))
      | "or" =>
          checkExactKeys j ["a", "b", "k"]
          pure (.pOr (← decodeProp fuel (← getField j "a")) (← decodeProp fuel (← getField j "b")))
      | "imp" =>
          checkExactKeys j ["a", "b", "k"]
          pure (.pImp (← decodeProp fuel (← getField j "a")) (← decodeProp fuel (← getField j "b")))
      | "not" =>
          checkExactKeys j ["a", "k"]
          pure (.pNot (← decodeProp fuel (← getField j "a")))
      | other => throw s!"unsupported proposition kind: {other}"

def decodeRule (fuel : Nat) (j : Json) : Except String CoreRule := do
  let kind ← getStrField j "k"
  match kind with
  | "exact_hyp" =>
      checkExactKeys j ["k", "name"]
      pure (.exactHyp (← getStrField j "name"))
  | "abs_nonneg" =>
      checkExactKeys j ["e", "k"]
      pure (.absNonneg (← decodeExpr fuel (← getField j "e")))
  | "int_parity_chain" =>
      checkExactKeys j ["a", "b", "c", "k"]
      pure (.intParityChain (← getStrField j "a") (← getStrField j "b") (← getStrField j "c"))
  | "modus_ponens" =>
      checkExactKeys j ["arg", "imp", "k"]
      pure (.modusPonens (← getStrField j "imp") (← getStrField j "arg"))
  | other => throw s!"unsupported justification rule: {other}"

def decodeBinder (j : Json) : Except String (String × String) := do
  checkExactKeys j ["name", "ty"]
  let nm ← getStrField j "name"
  let ty ← getStrField j "ty"
  if nm.isEmpty then throw "empty binder name"
  if ty != "Int" && ty != "Prop" then
    throw s!"unsupported binder type outside certified fragment: {ty}"
  pure (nm, ty)

def decodeAssumption (fuel : Nat) (j : Json) : Except String (String × CoreProp) := do
  checkExactKeys j ["name", "prop"]
  let nm ← getStrField j "name"
  if nm.isEmpty then throw "empty assumption name"
  let p ← decodeProp fuel (← getField j "prop")
  pure (nm, p)

def decodeStep (fuel : Nat) (j : Json) : Except String TexStep := do
  let kind ← getStrField j "k"
  match kind with
  | "have_named" =>
      checkExactKeys j ["deps", "k", "name", "prop", "rule"]
      let nm ← getStrField j "name"
      if nm.isEmpty then throw "empty step name"
      let rawDeps ← getArrField j "deps"
      let deps ← rawDeps.mapM Json.getStr?
      let p ← decodeProp fuel (← getField j "prop")
      let r ← decodeRule fuel (← getField j "rule")
      pure { surface := .haveNamed nm deps p, rule := r }
  | "since_anon" =>
      checkExactKeys j ["deps", "k", "prop", "rule"]
      let rawDeps ← getArrField j "deps"
      let deps ← rawDeps.mapM Json.getStr?
      let p ← decodeProp fuel (← getField j "prop")
      let r ← decodeRule fuel (← getField j "rule")
      pure { surface := .sinceAnon deps p, rule := r }
  | other => throw s!"unsupported step kind: {other}"

structure DecodedForwardWire where
  frontend : String
  name : String
  binders : List (String × String)
  assumptions : List (String × CoreProp)
  steps : List TexStep
  goal : CoreProp
  deriving Repr, DecidableEq

def decodeForwardWire (rawJson : String) : Except String DecodedForwardWire := do
  let j ← Json.parse rawJson
  -- Canonical compact JSON check (rejects duplicate keys & alternate encodings)
  if j.compress != rawJson then
    throw "non-canonical wire JSON rejected fail-closed"
  checkExactKeys j ["assumptions", "binders", "frontend", "goal", "name", "steps"]
  let fe ← getStrField j "frontend"
  if fe != "python" && fe != "tex" && fe != "discourse" then
    throw s!"unsupported frontend: {fe}"
  let nm ← getStrField j "name"
  if nm.isEmpty then throw "empty theorem name"
  let rawBinders ← getArrField j "binders"
  let binders ← rawBinders.mapM decodeBinder
  let rawAssms ← getArrField j "assumptions"
  let assms ← rawAssms.mapM (decodeAssumption 32)
  let rawSteps ← getArrField j "steps"
  let steps ← rawSteps.mapM (decodeStep 32)
  let goal ← decodeProp 32 (← getField j "goal")
  pure {
    frontend := fe
    name := nm
    binders := binders
    assumptions := assms
    steps := steps
    goal := goal
  }

-- ============================================================================
-- Section 2: Verified Lean 4 Source Emitter for the Certified Fragment
-- ============================================================================

def emitLeanExpr : CoreExpr → String
  | .lit n => if n < 0 then s!"({n} : Int)" else s!"({n} : Int)"
  | .var x => x
  | .add e₁ e₂ => s!"({emitLeanExpr e₁} + {emitLeanExpr e₂})"
  | .sub e₁ e₂ => s!"({emitLeanExpr e₁} - {emitLeanExpr e₂})"
  | .mul e₁ e₂ => s!"({emitLeanExpr e₁} * {emitLeanExpr e₂})"
  | .neg e => s!"(-{emitLeanExpr e})"
  | .abs e => s!"(if ({emitLeanExpr e}) < 0 then -({emitLeanExpr e}) else ({emitLeanExpr e}))"

def emitLeanProp : CoreProp → String
  | .pTrue => "True"
  | .pFalse => "False"
  | .pVar x => x
  | .cmp .eq l r => s!"({emitLeanExpr l} = {emitLeanExpr r})"
  | .cmp .ne l r => s!"({emitLeanExpr l} ≠ {emitLeanExpr r})"
  | .cmp .le l r => s!"({emitLeanExpr l} ≤ {emitLeanExpr r})"
  | .cmp .lt l r => s!"({emitLeanExpr l} < {emitLeanExpr r})"
  | .cmp .ge l r => s!"({emitLeanExpr l} ≥ {emitLeanExpr r})"
  | .cmp .gt l r => s!"({emitLeanExpr l} > {emitLeanExpr r})"
  | .pAnd p q => s!"({emitLeanProp p} ∧ {emitLeanProp q})"
  | .pOr p q => s!"({emitLeanProp p} ∨ {emitLeanProp q})"
  | .pImp p q => s!"({emitLeanProp p} → {emitLeanProp q})"
  | .pNot p => s!"(¬ {emitLeanProp p})"

def emitRuleTactic : CoreRule → String
  | .exactHyp nm => s!"exact {nm}"
  | .absNonneg _ => "split <;> omega"
  | .intParityChain _ _ _ => "omega"
  | .modusPonens hImp hArg => s!"exact {hImp} {hArg}"

def emitStepLine (st : CheckedStep) : String :=
  s!"  have {st.name} : {emitLeanProp st.prop} := by {emitRuleTactic st.rule}"

def findGoalWitness (ctx : List (String × CoreProp)) (goal : CoreProp) : String :=
  match ctx.find? (fun p => normalizeRel p.2 == normalizeRel goal) with
  | some (nm, _) => s!"  exact {nm}"
  | none => "  omega"

def emitVerifiedLean4Source (binders : List (String × String)) (core : CoreTheorem) : String :=
  let bStr := String.intercalate " " (binders.map (fun b => s!"({b.1} : {b.2})"))
  let aStr := String.intercalate " " (core.assumptions.map (fun a => s!"({a.1} : {emitLeanProp a.2})"))
  let sigParts := ([bStr, aStr].filter (fun s => !s.isEmpty))
  let sig := String.intercalate " " sigParts
  let sigSep := if sig.isEmpty then "" else s!" {sig}"
  let stepLines := core.steps.map emitStepLine
  let finalCtx := core.steps.reverse.map (fun s => (s.name, s.prop)) ++ core.assumptions
  let closing := findGoalWitness finalCtx core.goal
  let body := String.intercalate "\n" (stepLines ++ [closing])
  s!"namespace MorphGenerated\n\ntheorem {core.name}{sigSep} : {emitLeanProp core.goal} := by\n{body}\n\nend MorphGenerated\n\n#print axioms MorphGenerated.{core.name}\n"

-- ============================================================================
-- Section 3: Production Checked Forward Translation Boundary & Soundness Proofs
-- ============================================================================

structure ForwardWireCert where
  frontend : String
  theoremName : String
  binders : List (String × String)
  decodedAssumptions : List (String × CoreProp)
  decodedGoal : CoreProp
  core : CoreTheorem
  target : LeanTarget
  emittedLean4 : String
  deriving Repr, DecidableEq

/-- Total, kernel-reducible certification of an already-decoded `DecodedForwardWire`.
    Checks frontend & binder-type allowlists, lowers via `lowerTex`, checks via
    `checkCoreTheorem`, and emits standalone Lean 4 source. -/
def certifyDecodedWire (w : DecodedForwardWire) : Except String ForwardWireCert :=
  if w.frontend != "python" && w.frontend != "tex" && w.frontend != "discourse" then
    .error s!"unsupported frontend: {w.frontend}"
  else if w.name.isEmpty then
    .error "empty theorem name"
  else if w.binders.any (fun b => b.1.isEmpty || (b.2 != "Int" && b.2 != "Prop")) then
    .error "unsupported binder outside certified fragment"
  else
    let texView : TexTheorem := {
      name := w.name
      assumptions := w.assumptions
      steps := w.steps
      goal := w.goal
    }
    let core := lowerTex texView
    if checkCoreTheorem core then
      .ok {
        frontend := w.frontend
        theoremName := w.name
        binders := w.binders
        decodedAssumptions := w.assumptions
        decodedGoal := w.goal
        core := core
        target := emitLeanTarget core
        emittedLean4 := emitVerifiedLean4Source w.binders core
      }
    else
      .error "forward wire rejected by verified Core checker"

/-- Full end-to-end production entry point: parses canonical JSON via
    `decodeForwardWire` (fail-closed on duplicate/unknown keys, ambiguous raw `|`
    bars, unsupported types) and certifies via `certifyDecodedWire`. -/
def certifyForwardWire (rawJson : String) : Except String ForwardWireCert := do
  let w ← decodeForwardWire rawJson
  certifyDecodedWire w

/-- Machine-readable JSON response for production Python bridge invocation. -/
def certifyForwardWireToJson (rawJson : String) : String :=
  match certifyForwardWire rawJson with
  | .ok cert =>
      Json.compress (Json.mkObj [
        ("ok", Json.bool true),
        ("frontend", Json.str cert.frontend),
        ("theorem_name", Json.str cert.theoremName),
        ("decl_name", Json.str cert.target.declName),
        ("emitted_lean4", Json.str cert.emittedLean4)
      ])
  | .error err =>
      Json.compress (Json.mkObj [
        ("ok", Json.bool false),
        ("error", Json.str err)
      ])

theorem certifyDecodedWire_checks_exact_core (w : DecodedForwardWire) (cert : ForwardWireCert)
    (hok : certifyDecodedWire w = .ok cert) :
    checkCoreTheorem cert.core = true ∧ cert.target = emitLeanTarget cert.core := by
  unfold certifyDecodedWire at hok
  split at hok
  · simp at hok
  · split at hok
    · simp at hok
    · split at hok
      · simp at hok
      · dsimp only at hok
        split at hok
        · rename_i hchk
          simp only [Except.ok.injEq] at hok
          subst hok
          exact ⟨hchk, rfl⟩
        · simp at hok

theorem certifyDecodedWire_preserves_source_statement (w : DecodedForwardWire) (cert : ForwardWireCert)
    (hok : certifyDecodedWire w = .ok cert)
    (vEnv : String → Int) (pEnv : String → Prop) :
    evalProp vEnv pEnv cert.target.targetProp ↔
    evalProp vEnv pEnv (coreStatement cert.decodedAssumptions cert.decodedGoal) := by
  unfold certifyDecodedWire at hok
  split at hok
  · simp at hok
  · split at hok
    · simp at hok
    · split at hok
      · simp at hok
      · dsimp only at hok
        split at hok
        · simp only [Except.ok.injEq] at hok
          subst hok
          rw [emitLeanTarget_preserves_statement]
          exact tex_lowering_preserves_statement_semantics
            { name := w.name, assumptions := w.assumptions, steps := w.steps, goal := w.goal } vEnv pEnv
        · simp at hok

/-- Certified acceptance guarantees the checked Core invariant and exact target emission. -/
theorem certifyForwardWire_checks_exact_core (rawJson : String) (cert : ForwardWireCert)
    (hok : certifyForwardWire rawJson = .ok cert) :
    checkCoreTheorem cert.core = true ∧ cert.target = emitLeanTarget cert.core := by
  unfold certifyForwardWire at hok
  cases hd : decodeForwardWire rawJson with
  | error e => simp [hd, Bind.bind, Except.bind] at hok
  | ok w =>
      simp only [hd, Bind.bind, Except.bind] at hok
      exact certifyDecodedWire_checks_exact_core w cert hok

/-- Certified acceptance preserves the independently decoded source statement
    identically in every integer/propositional valuation. -/
theorem certifyForwardWire_preserves_source_statement (rawJson : String) (cert : ForwardWireCert)
    (hok : certifyForwardWire rawJson = .ok cert)
    (vEnv : String → Int) (pEnv : String → Prop) :
    evalProp vEnv pEnv cert.target.targetProp ↔
    evalProp vEnv pEnv (coreStatement cert.decodedAssumptions cert.decodedGoal) := by
  unfold certifyForwardWire at hok
  cases hd : decodeForwardWire rawJson with
  | error e => simp [hd, Bind.bind, Except.bind] at hok
  | ok w =>
      simp only [hd, Bind.bind, Except.bind] at hok
      exact certifyDecodedWire_preserves_source_statement w cert hok vEnv pEnv

/-- Main Production Boundary Soundness Theorem:
    if `certifyForwardWire rawJson = .ok cert`, then BOTH the emitted target
    statement AND the independently decoded source statement are semantically
    valid in every valuation `(vEnv, pEnv)`. -/
theorem certifyForwardWire_sound (rawJson : String) (cert : ForwardWireCert)
    (hok : certifyForwardWire rawJson = .ok cert)
    (vEnv : String → Int) (pEnv : String → Prop) :
    evalProp vEnv pEnv cert.target.targetProp ∧
    evalProp vEnv pEnv (coreStatement cert.decodedAssumptions cert.decodedGoal) := by
  have ⟨hchk, htgt⟩ := certifyForwardWire_checks_exact_core rawJson cert hok
  have hsem : evalProp vEnv pEnv cert.target.targetProp := by
    rw [htgt, emitLeanTarget_preserves_statement]
    exact checkCoreTheorem_sound cert.core hchk vEnv pEnv
  have hiff := certifyForwardWire_preserves_source_statement rawJson cert hok vEnv pEnv
  exact ⟨hsem, hiff.1 hsem⟩

-- ============================================================================
-- Section 4: Kernel-Checked Non-Vacuity & Fail-Closed Rejection Theorems
-- ============================================================================

def sampleDecodedPythonScopedImp : DecodedForwardWire :=
  { frontend := "python"
    name := "scoped_imp"
    binders := [("p", "Prop"), ("q", "Prop")]
    assumptions := [("hp", .pVar "p"), ("hq", .pVar "q")]
    steps := [{ surface := .haveNamed "_ret" ["hp"] (.pVar "p"), rule := .exactHyp "hp" }]
    goal := .pVar "p" }

def sampleDecodedTexT43AnonSince : DecodedForwardWire :=
  { frontend := "tex"
    name := "T43_anon_since"
    binders := [("a", "Int"), ("b", "Int"), ("c", "Int")]
    assumptions := sampleTexT43AnonSince.assumptions
    steps := sampleTexT43AnonSince.steps
    goal := sampleTexT43AnonSince.goal }

def sampleDecodedTexAbsNonneg : DecodedForwardWire :=
  { frontend := "tex"
    name := "abs_diff_nonneg"
    binders := [("a", "Int"), ("b", "Int")]
    assumptions := sampleTexAbsNonneg.assumptions
    steps := sampleTexAbsNonneg.steps
    goal := sampleTexAbsNonneg.goal }

def sampleDecodedDiscourseMP : DecodedForwardWire :=
  { frontend := "discourse"
    name := "discourse_mp"
    binders := [("p", "Prop"), ("q", "Prop")]
    assumptions := sampleDiscourseScoped.assumptions
    steps := sampleDiscourseScoped.steps
    goal := sampleDiscourseScoped.goal }

def sampleDecodedUnsupportedReal : DecodedForwardWire :=
  { frontend := "tex"
    name := "real_unsupported"
    binders := [("x", "Real")]
    assumptions := []
    steps := []
    goal := .pTrue }

def sampleDecodedUnknownFrontend : DecodedForwardWire :=
  { frontend := "untrusted_lang"
    name := "bad_fe"
    binders := []
    assumptions := []
    steps := []
    goal := .pTrue }

def sampleDecodedFalseNeg02 : DecodedForwardWire :=
  { frontend := "tex"
    name := "NEG_02_false"
    binders := [("a", "Int"), ("b", "Int"), ("c", "Int")]
    assumptions := sampleNeg02False.assumptions
    steps := sampleNeg02False.steps
    goal := sampleNeg02False.goal }

theorem nonvacuous_decoded_python_scoped_imp :
    (certifyDecodedWire sampleDecodedPythonScopedImp).isOk = true := by
  decide

theorem nonvacuous_decoded_tex_t43_anon_since :
    (certifyDecodedWire sampleDecodedTexT43AnonSince).isOk = true := by
  decide

theorem nonvacuous_decoded_tex_abs_nonneg :
    (certifyDecodedWire sampleDecodedTexAbsNonneg).isOk = true := by
  decide

theorem nonvacuous_decoded_discourse_mp :
    (certifyDecodedWire sampleDecodedDiscourseMP).isOk = true := by
  decide

theorem certifyDecodedWire_rejects_unsupported_real_type :
    (certifyDecodedWire sampleDecodedUnsupportedReal).isOk = false := by
  decide

theorem certifyDecodedWire_rejects_unknown_frontend :
    (certifyDecodedWire sampleDecodedUnknownFrontend).isOk = false := by
  decide

theorem certifyDecodedWire_rejects_false_neg02 :
    (certifyDecodedWire sampleDecodedFalseNeg02).isOk = false := by
  decide

end Morph.ForwardWire
