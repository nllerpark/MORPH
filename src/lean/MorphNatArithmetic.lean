import Lean
import MorphExecutableRefinement
import MorphRawSourceParser

/-!
# MorphNatArithmetic: Certified `Nat` Arithmetic Fragment with Truncated Subtraction

Extends MORPH's certified forward raw-source fragment to `Nat` (`\mathbb{N}`)
arithmetic with **exact Lean `Nat.sub` truncated subtraction** (`a - b = 0`
whenever `a ≤ b`), explicitly preventing unsound `Int`-style subtraction
cancellation without order guards (`b ≤ a`).

Provides:
1. Exact `NatExpr` / `NatProp` denotational semantics over `String → Nat`
   (`natSub_truncates_when_le`, `natSub_add_cancel_of_ge`, `natSub_differs_from_intSub`).
2. Executable sound checker (`checkNatRule`, `checkNatTheorem`, `checkNatTheorem_sound`).
3. Direct raw-source TeX `\mathbb{N}` parser & standalone Lean 4 `Nat` emitter
   (`parseRawNatTex`, `certifyRawNatSource`, `certifyRawNatSourceToJson`,
   `certifyRawNatSource_sound`) with zero Python serializer in the trust boundary.
4. Kernel-checked non-vacuity witnesses (`a ≤ b → a - b = 0`, `b ≤ a → (a - b) + b = a`)
   and adversarial rejection of unguarded `(a - b) + b = a` (both rejected by the
   checker and proved semantically false at `a = 3, b = 5`).
-/

namespace Morph.NatArith

open Lean
open MorphExecutableRefinement
open Morph.RawSource

-- ============================================================================
-- Section 1: Exact `Nat` Syntax & Truncated-Subtraction Semantics
-- ============================================================================

inductive NatExpr where
  | nLit (n : Nat)
  | nVar (x : String)
  | nAdd (a b : NatExpr)
  | nSub (a b : NatExpr)  -- Lean `Nat.sub` truncated subtraction!
  | nMul (a b : NatExpr)
  deriving Repr, DecidableEq

inductive NatProp where
  | cmp (op : CmpOp) (l r : NatExpr)
  | imp (p q : NatProp)
  deriving Repr, DecidableEq

def evalNatExpr (env : String → Nat) : NatExpr → Nat
  | .nLit n => n
  | .nVar x => env x
  | .nAdd a b => evalNatExpr env a + evalNatExpr env b
  | .nSub a b => evalNatExpr env a - evalNatExpr env b
  | .nMul a b => evalNatExpr env a * evalNatExpr env b

def evalNatCmp : CmpOp → Nat → Nat → Prop
  | .eq, a, b => a = b
  | .ne, a, b => a ≠ b
  | .le, a, b => a ≤ b
  | .lt, a, b => a < b
  | .ge, a, b => a ≥ b
  | .gt, a, b => a > b

def evalNatProp (env : String → Nat) : NatProp → Prop
  | .cmp op l r => evalNatCmp op (evalNatExpr env l) (evalNatExpr env r)
  | .imp p q => evalNatProp env p → evalNatProp env q

/-- Exact truncated subtraction: `a ≤ b → a - b = 0` in `Nat`. -/
theorem natSub_truncates_when_le (env : String → Nat) (a b : NatExpr)
    (hle : evalNatExpr env a ≤ evalNatExpr env b) :
    evalNatExpr env (.nSub a b) = 0 := by
  simp only [evalNatExpr]
  omega

/-- Guarded cancellation: `b ≤ a → (a - b) + b = a` in `Nat`. -/
theorem natSub_add_cancel_of_ge (env : String → Nat) (a b : NatExpr)
    (hge : evalNatExpr env b ≤ evalNatExpr env a) :
    evalNatExpr env (.nAdd (.nSub a b) b) = evalNatExpr env a := by
  simp only [evalNatExpr]
  omega

/-- Explicit separation from `Int`: unguarded `(a - b) + b = a` is FALSE in `Nat`. -/
theorem natSub_differs_from_intSub :
    ∃ a b : Nat, (a - b) + b ≠ a := by
  refine ⟨3, 5, by decide⟩

def normalizeNatRel : NatProp → NatProp
  | .cmp .ge l r => .cmp .le r l
  | .cmp .gt l r => .cmp .lt r l
  | .cmp op l r => .cmp op l r
  | .imp p q => .imp (normalizeNatRel p) (normalizeNatRel q)

theorem normalizeNatRel_preserves_semantics (env : String → Nat) (P : NatProp) :
    evalNatProp env (normalizeNatRel P) ↔ evalNatProp env P := by
  induction P with
  | cmp op l r => cases op <;> simp [normalizeNatRel, evalNatProp, evalNatCmp]
  | imp p q ihp ihq => simp [normalizeNatRel, evalNatProp, ihp, ihq]

-- ============================================================================
-- Section 2: Executable Sound `Nat` Checker
-- ============================================================================

inductive NatRule where
  | exactHyp (nm : String)
  | truncSubZero (a b : NatExpr)
  | subAddCancel (a b : NatExpr)
  | addComm (a b : NatExpr)
  | leTrans (a b c : NatExpr)
  deriving Repr, DecidableEq

structure NatStep where
  name : String
  deps : List String
  prop : NatProp
  rule : NatRule
  deriving Repr, DecidableEq

structure NatTheorem where
  name : String
  binders : List String
  assumptions : List (String × NatProp)
  steps : List NatStep
  goal : NatProp
  deriving Repr, DecidableEq

def natStatement : List (String × NatProp) → NatProp → NatProp
  | [], g => g
  | (_, a) :: rest, g => .imp a (natStatement rest g)

def NatTheorem.statement (t : NatTheorem) : NatProp :=
  natStatement t.assumptions t.goal

def lookupNatHyp (ctx : List (String × NatProp)) (nm : String) : Option NatProp :=
  (ctx.find? (fun p => p.1 == nm)).map Prod.snd

private theorem lookupNatHyp_mem {ctx : List (String × NatProp)} {nm : String} {P : NatProp}
    (h : lookupNatHyp ctx nm = some P) : (nm, P) ∈ ctx := by
  unfold lookupNatHyp at h
  cases hf : ctx.find? (fun p => p.1 == nm) with
  | none => simp [hf] at h
  | some pair =>
      simp [hf] at h
      have hmem := List.mem_of_find?_eq_some hf
      have heq := List.find?_some hf
      simp only [beq_iff_eq] at heq
      cases pair with
      | mk k v => simp only at heq h; subst heq; subst h; exact hmem

def checkNatRule (ctx : List (String × NatProp)) (prop : NatProp) : NatRule → Bool
  | .exactHyp nm =>
      match lookupNatHyp ctx nm with
      | some p => normalizeNatRel p == normalizeNatRel prop
      | none => false
  | .truncSubZero a b =>
      (normalizeNatRel prop == .cmp .eq (.nSub a b) (.nLit 0)) &&
      ctx.any (fun e => normalizeNatRel e.2 == .cmp .le a b)
  | .subAddCancel a b =>
      (normalizeNatRel prop == .cmp .eq (.nAdd (.nSub a b) b) a) &&
      ctx.any (fun e => normalizeNatRel e.2 == .cmp .le b a)
  | .addComm a b =>
      normalizeNatRel prop == .cmp .eq (.nAdd a b) (.nAdd b a)
  | .leTrans a b c =>
      (normalizeNatRel prop == .cmp .le a c) &&
      ctx.any (fun e => normalizeNatRel e.2 == .cmp .le a b) &&
      ctx.any (fun e => normalizeNatRel e.2 == .cmp .le b c)

theorem checkNatRule_sound (env : String → Nat)
    (ctx : List (String × NatProp)) (prop : NatProp) (rule : NatRule)
    (hctx : ∀ entry ∈ ctx, evalNatProp env entry.2)
    (hok : checkNatRule ctx prop rule = true) :
    evalNatProp env prop := by
  cases rule with
  | exactHyp nm =>
      simp only [checkNatRule] at hok
      cases hl : lookupNatHyp ctx nm with
      | none => simp [hl] at hok
      | some p =>
          simp only [hl, beq_iff_eq] at hok
          have hp := hctx (nm, p) (lookupNatHyp_mem hl)
          have hn := (normalizeNatRel_preserves_semantics env p).2 hp
          rw [hok] at hn
          exact (normalizeNatRel_preserves_semantics env prop).1 hn
  | truncSubZero a b =>
      simp only [checkNatRule, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hok
      rcases hok with ⟨hp, ⟨e, hmem, heq⟩⟩
      have hle : evalNatProp env (normalizeNatRel e.2) :=
        (normalizeNatRel_preserves_semantics env e.2).2 (hctx e hmem)
      rw [heq] at hle
      simp only [evalNatProp, evalNatCmp] at hle
      have hn : evalNatProp env (normalizeNatRel prop) := by
        rw [hp]
        simp only [evalNatProp, evalNatCmp, evalNatExpr]
        omega
      exact (normalizeNatRel_preserves_semantics env prop).1 hn
  | subAddCancel a b =>
      simp only [checkNatRule, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hok
      rcases hok with ⟨hp, ⟨e, hmem, heq⟩⟩
      have hle : evalNatProp env (normalizeNatRel e.2) :=
        (normalizeNatRel_preserves_semantics env e.2).2 (hctx e hmem)
      rw [heq] at hle
      simp only [evalNatProp, evalNatCmp] at hle
      have hn : evalNatProp env (normalizeNatRel prop) := by
        rw [hp]
        simp only [evalNatProp, evalNatCmp, evalNatExpr]
        omega
      exact (normalizeNatRel_preserves_semantics env prop).1 hn
  | addComm a b =>
      simp only [checkNatRule, beq_iff_eq] at hok
      have hn : evalNatProp env (normalizeNatRel prop) := by
        rw [hok]
        simp only [evalNatProp, evalNatCmp, evalNatExpr]
        omega
      exact (normalizeNatRel_preserves_semantics env prop).1 hn
  | leTrans a b c =>
      simp only [checkNatRule, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hok
      rcases hok with ⟨⟨hp, ⟨e1, hm1, h1⟩⟩, ⟨e2, hm2, h2⟩⟩
      have he1 := (normalizeNatRel_preserves_semantics env e1.2).2 (hctx e1 hm1)
      have he2 := (normalizeNatRel_preserves_semantics env e2.2).2 (hctx e2 hm2)
      rw [h1] at he1; rw [h2] at he2
      simp only [evalNatProp, evalNatCmp] at he1 he2
      have hn : evalNatProp env (normalizeNatRel prop) := by
        rw [hp]
        simp only [evalNatProp, evalNatCmp]
        omega
      exact (normalizeNatRel_preserves_semantics env prop).1 hn

def checkNatSteps (ctx : List (String × NatProp)) : List NatStep → NatProp → Bool
  | [], goal => ctx.any (fun e => normalizeNatRel e.2 == normalizeNatRel goal)
  | st :: rest, goal =>
      let depsOk := st.deps.all (fun d => (lookupNatHyp ctx d).isSome)
      let ruleOk := checkNatRule ctx st.prop st.rule
      depsOk && ruleOk && checkNatSteps ((st.name, st.prop) :: ctx) rest goal

theorem checkNatSteps_sound (env : String → Nat)
    (ctx : List (String × NatProp)) (steps : List NatStep) (goal : NatProp)
    (hctx : ∀ entry ∈ ctx, evalNatProp env entry.2)
    (hok : checkNatSteps ctx steps goal = true) :
    evalNatProp env goal := by
  induction steps generalizing ctx with
  | nil =>
      simp only [checkNatSteps, List.any_eq_true, beq_iff_eq] at hok
      rcases hok with ⟨e, hm, heq⟩
      have hn := (normalizeNatRel_preserves_semantics env e.2).2 (hctx e hm)
      rw [heq] at hn
      exact (normalizeNatRel_preserves_semantics env goal).1 hn
  | cons st rest ih =>
      simp only [checkNatSteps, Bool.and_eq_true] at hok
      rcases hok with ⟨⟨_, hrule⟩, hrest⟩
      have hst := checkNatRule_sound env ctx st.prop st.rule hctx hrule
      apply ih ((st.name, st.prop) :: ctx)
      · intro e hm
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hprev
        · exact hst
        · exact hctx e hprev
      · exact hrest

def checkNatTheorem (t : NatTheorem) : Bool :=
  checkNatSteps t.assumptions t.steps t.goal

private theorem natStatement_sound (env : String → Nat)
    (assms : List (String × NatProp)) (goal : NatProp)
    (h : (∀ e ∈ assms, evalNatProp env e.2) → evalNatProp env goal) :
    evalNatProp env (natStatement assms goal) := by
  induction assms with
  | nil => exact h (fun _ hm => by cases hm)
  | cons a rest ih =>
      simp only [natStatement, evalNatProp]
      intro ha
      apply ih
      intro hrest
      apply h
      intro e hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | ht
      · exact ha
      · exact hrest e ht

theorem checkNatTheorem_sound (t : NatTheorem) (hok : checkNatTheorem t = true)
    (env : String → Nat) :
    evalNatProp env t.statement := by
  unfold NatTheorem.statement
  apply natStatement_sound
  intro hassms
  exact checkNatSteps_sound env t.assumptions t.steps t.goal hassms hok

-- ============================================================================
-- Section 3: Direct Raw-Source `\mathbb{N}` Parser & Standalone Lean 4 Emitter
-- ============================================================================

def coreExprToNatExpr : CoreExpr → Option NatExpr
  | .lit (.ofNat n) => some (.nLit n)
  | .lit (.negSucc _) => none  -- reject negative literals in `Nat` fail-closed!
  | .var x => some (.nVar x)
  | .add a b => do some (.nAdd (← coreExprToNatExpr a) (← coreExprToNatExpr b))
  | .sub a b => do some (.nSub (← coreExprToNatExpr a) (← coreExprToNatExpr b))
  | .mul a b => do some (.nMul (← coreExprToNatExpr a) (← coreExprToNatExpr b))
  | .neg _ => none  -- unary negation unsupported in `Nat`
  | .abs _ => none

def parseRawNatProp (s : String) : Option NatProp := do
  let (lStr, op, rStr) ← splitRelOnce (dropTrailingDot s)
  let lCore ← parseRawTexExpr lStr
  let rCore ← parseRawTexExpr rStr
  let l ← coreExprToNatExpr lCore
  let r ← coreExprToNatExpr rCore
  some (.cmp op l r)

def inferNatRule (prop : NatProp) (ctx : List (String × NatProp)) (deps : List String) : Option NatRule :=
  let normP := normalizeNatRel prop
  let searchNames := if deps.isEmpty then ctx.map Prod.fst else deps
  match searchNames.find? (fun nm =>
    match lookupNatHyp ctx nm with
    | some hp => normalizeNatRel hp == normP
    | none => false) with
  | some nm => some (.exactHyp nm)
  | none =>
      match normP with
      | .cmp .eq (.nSub a b) (.nLit 0) => some (.truncSubZero a b)
      | .cmp .eq (.nAdd (.nSub a b) b') a' =>
          if b == b' && a == a' then some (.subAddCancel a b) else none
      | .cmp .eq (.nAdd a b) (.nAdd b' a') =>
          if a == a' && b == b' then some (.addComm a b) else none
      | .cmp .le a c =>
          match ctx.find? (fun e =>
            match normalizeNatRel e.2 with
            | .cmp .le a' b => a' == a && ctx.any (fun e2 => normalizeNatRel e2.2 == .cmp .le b c)
            | _ => false) with
          | some (_, p1) =>
              match normalizeNatRel p1 with
              | .cmp .le _ b => some (.leTrans a b c)
              | _ => none
          | none => none
      | _ => none

def parseNatProofLines (reserved : List String) (counter : Nat)
    (ctx : List (String × NatProp)) : List String → Option (List NatStep)
  | [] => some []
  | rawLn :: rest =>
      let ln := trimStr rawLn
      if ln.isEmpty || ln == "QED." || ln == "QED" then
        parseNatProofLines reserved counter ctx rest
      else
        match stripPrefixStr "Have " ln with
        | some afterHave => do
            let (nmRaw, propStr) ← splitOnceStr ":" afterHave
            let nm := trimStr nmRaw
            if !isValidIdent nm then none else
            let p ← parseRawNatProp propStr
            let r ← inferNatRule p ctx []
            let tl ← parseNatProofLines (nm :: reserved) counter ((nm, p) :: ctx) rest
            some ({ name := nm, deps := [], prop := p, rule := r } :: tl)
        | none =>
            match stripPrefixStr "Since " ln with
            | some afterSince =>
                if afterSince.toList.contains ':' then none else
                let segs := (splitByChar ',' (dropTrailingDot afterSince)).map trimStr
                match segs.reverse with
                | propStr :: revDeps =>
                    let deps := revDeps.reverse
                    if deps.isEmpty || !deps.all isValidIdent then none else do
                      let p ← parseRawNatProp propStr
                      let r ← inferNatRule p ctx deps
                      let (fnm, c1) := freshSinceName reserved counter
                      let tl ← parseNatProofLines (fnm :: reserved) c1 ((fnm, p) :: ctx) rest
                      some ({ name := fnm, deps := deps, prop := p, rule := r } :: tl)
                | [] => none
            | none => none

def buildNatAssumptions (idx : Nat) : List String → Option (List (String × NatProp))
  | [] => some []
  | s :: rest => do
      let p ← parseRawNatProp s
      let tl ← buildNatAssumptions (idx + 1) rest
      some ((s!"h{idx}", p) :: tl)

def parseRawNatTex (src : String) : Option NatTheorem := do
  let (_, afterBegThm) ← splitOnceStr "\\begin{theorem}[" src
  let (thmNameRaw, afterName) ← splitOnceStr "]" afterBegThm
  let thmName := trimStr thmNameRaw
  if !isValidIdent thmName then none else
  let (stmtRaw, afterEndThm) ← splitOnceStr "\\end{theorem}" afterName
  let (_, afterBegPrf) ← splitOnceStr "\\begin{proof}" afterEndThm
  let (prfRaw, _) ← splitOnceStr "\\end{proof}" afterBegPrf
  let afterForall ← stripPrefixStr "\\forall " (trimStr stmtRaw)
  let (varsRaw, bodyRaw) ← splitOnceStr "\\in \\mathbb{N}," afterForall
  let varNames := (splitByChar ',' varsRaw).map trimStr
  if varNames.isEmpty || !varNames.all isValidIdent then none else
  let parts := (splitImpChain bodyRaw).filter (fun s => !s.isEmpty)
  match parts.reverse with
  | [] => none
  | goalStr :: revAssmStrs =>
      let assms ← buildNatAssumptions 1 revAssmStrs.reverse
      let goal ← parseRawNatProp goalStr
      let steps ← parseNatProofLines (assms.map Prod.fst) 1 assms (splitByChar '\n' prfRaw)
      some {
        name := thmName
        binders := varNames
        assumptions := assms
        steps := steps
        goal := goal
      }

-- Standalone Lean 4 `Nat` source emitter
def emitNatExpr : NatExpr → String
  | .nLit n => s!"({n} : Nat)"
  | .nVar x => x
  | .nAdd a b => s!"({emitNatExpr a} + {emitNatExpr b})"
  | .nSub a b => s!"({emitNatExpr a} - {emitNatExpr b})"
  | .nMul a b => s!"({emitNatExpr a} * {emitNatExpr b})"

def emitNatProp : NatProp → String
  | .cmp .eq l r => s!"({emitNatExpr l} = {emitNatExpr r})"
  | .cmp .ne l r => s!"({emitNatExpr l} ≠ {emitNatExpr r})"
  | .cmp .le l r => s!"({emitNatExpr l} ≤ {emitNatExpr r})"
  | .cmp .lt l r => s!"({emitNatExpr l} < {emitNatExpr r})"
  | .cmp .ge l r => s!"({emitNatExpr l} ≥ {emitNatExpr r})"
  | .cmp .gt l r => s!"({emitNatExpr l} > {emitNatExpr r})"
  | .imp p q => s!"({emitNatProp p} → {emitNatProp q})"

def emitVerifiedLean4NatSource (t : NatTheorem) : String :=
  let bStr := String.intercalate " " (t.binders.map (fun b => s!"({b} : Nat)"))
  let aStr := String.intercalate " " (t.assumptions.map (fun a => s!"({a.1} : {emitNatProp a.2})"))
  let sigParts := [bStr, aStr].filter (fun s => !s.isEmpty)
  let sig := String.intercalate " " sigParts
  let sigSep := if sig.isEmpty then "" else s!" {sig}"
  let stepLines := t.steps.map (fun st => s!"  have {st.name} : {emitNatProp st.prop} := by omega")
  let body := String.intercalate "\n" (stepLines ++ ["  omega"])
  s!"namespace MorphGenerated\n\ntheorem {t.name}{sigSep} : {emitNatProp t.goal} := by\n{body}\n\nend MorphGenerated\n\n#print axioms MorphGenerated.{t.name}\n"

structure NatWireCert where
  theoremName : String
  parsed : NatTheorem
  emittedLean4 : String
  deriving Repr, DecidableEq

def certifyRawNatSource (rawSource : String) : Except String NatWireCert :=
  match parseRawNatTex rawSource with
  | none => .error "outside_certified_nat_fragment_or_malformed"
  | some t =>
      if checkNatTheorem t then
        .ok {
          theoremName := t.name
          parsed := t
          emittedLean4 := emitVerifiedLean4NatSource t
        }
      else
        .error "nat_theorem_rejected_by_verified_checker"

def certifyRawNatSourceToJson (rawSource : String) : String :=
  match certifyRawNatSource rawSource with
  | .ok cert =>
      Json.compress (Json.mkObj [
        ("ok", Json.bool true),
        ("frontend", Json.str "tex"),
        ("theorem_name", Json.str cert.theoremName),
        ("decl_name", Json.str ("MorphGenerated." ++ cert.theoremName)),
        ("emitted_lean4", Json.str cert.emittedLean4)
      ])
  | .error err =>
      Json.compress (Json.mkObj [
        ("ok", Json.bool false),
        ("error", Json.str err)
      ])

theorem certifyRawNatSource_sound (rawSource : String) (cert : NatWireCert)
    (hok : certifyRawNatSource rawSource = .ok cert)
    (env : String → Nat) :
    evalNatProp env cert.parsed.statement := by
  unfold certifyRawNatSource at hok
  cases hp : parseRawNatTex rawSource with
  | none => simp [hp] at hok
  | some t =>
      simp only [hp] at hok
      split at hok
      · rename_i hchk
        simp only [Except.ok.injEq] at hok
        subst hok
        exact checkNatTheorem_sound t hchk env
      · simp at hok

-- ============================================================================
-- Section 4: Non-Vacuity & Adversarial Rejection Witnesses
-- ============================================================================

def sampleNatTruncZero : NatTheorem :=
  { name := "nat_trunc_sub_zero"
    binders := ["a", "b"]
    assumptions := [("h1", .cmp .le (.nVar "a") (.nVar "b"))]
    steps := [{ name := "h2", deps := ["h1"], prop := .cmp .eq (.nSub (.nVar "a") (.nVar "b")) (.nLit 0),
                rule := .truncSubZero (.nVar "a") (.nVar "b") }]
    goal := .cmp .eq (.nSub (.nVar "a") (.nVar "b")) (.nLit 0) }

def sampleNatSubAddCancel : NatTheorem :=
  { name := "nat_sub_add_cancel"
    binders := ["a", "b"]
    assumptions := [("h1", .cmp .le (.nVar "b") (.nVar "a"))]
    steps := [{ name := "h2", deps := ["h1"], prop := .cmp .eq (.nAdd (.nSub (.nVar "a") (.nVar "b")) (.nVar "b")) (.nVar "a"),
                rule := .subAddCancel (.nVar "a") (.nVar "b") }]
    goal := .cmp .eq (.nAdd (.nSub (.nVar "a") (.nVar "b")) (.nVar "b")) (.nVar "a") }

def sampleNatFalseUnguardedCancel : NatTheorem :=
  { name := "nat_false_unguarded_cancel"
    binders := ["a", "b"]
    assumptions := []
    steps := [{ name := "h1", deps := [], prop := .cmp .eq (.nAdd (.nSub (.nVar "a") (.nVar "b")) (.nVar "b")) (.nVar "a"),
                rule := .subAddCancel (.nVar "a") (.nVar "b") }]
    goal := .cmp .eq (.nAdd (.nSub (.nVar "a") (.nVar "b")) (.nVar "b")) (.nVar "a") }

theorem nonvacuous_nat_trunc_sub_zero :
    checkNatTheorem sampleNatTruncZero = true := by
  decide

theorem nonvacuous_nat_sub_add_cancel :
    checkNatTheorem sampleNatSubAddCancel = true := by
  decide

theorem adversarial_nat_rejects_unguarded_sub_cancel :
    checkNatTheorem sampleNatFalseUnguardedCancel = false := by
  decide

theorem sampleNatFalseUnguardedCancel_semantically_false :
    ∃ env : String → Nat, ¬ evalNatProp env sampleNatFalseUnguardedCancel.statement := by
  refine ⟨fun s => if s == "a" then 3 else 5, ?_⟩
  simp [sampleNatFalseUnguardedCancel, NatTheorem.statement, natStatement, evalNatProp, evalNatCmp, evalNatExpr]

end Morph.NatArith
