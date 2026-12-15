import MorphDependentCore

/-!
# Checked serialized Nat/Fin/Pi fragment

This is a small Lean-side certificate boundary for the serialized fragment
recognized by `dependent_nat_bridge.py`.  It is deliberately not a parser for
all Lean `Expr` values and says nothing about the correctness of that Python
implementation.  Serialized locals carry both a stable identity and the
claimed de Bruijn index; the checker verifies the claim against an explicit
injective scope.  Unsupported metadata is rejected.
-/

namespace Morph.DependentCore.Serialized

open Morph.DependentCore

inductive SerializedNat : Nat → Type where
  | local {n : Nat} (identity : String) (index : Fin n) : SerializedNat n
  | literal {n : Nat} (value : Nat) (typeName dictionaryName : String)
      (levels : List String) : SerializedNat n
  | successor {n : Nat} (constantName : String) (levels : List String)
      (argument : SerializedNat n) : SerializedNat n
  | add {n : Nat} (constantName : String) (levels : List String)
      (left right : SerializedNat n) : SerializedNat n
  deriving DecidableEq, Repr

inductive SerializedPositiveEvidence : Nat → Type where
  | natSuccPos {n : Nat} (constantName : String) (levels : List String)
      (bound : SerializedNat n) : SerializedPositiveEvidence n
  deriving Repr

inductive SerializedTerm : Nat → Type where
  | natural {n : Nat} (expression : SerializedNat n) : SerializedTerm n
  | finZero {n : Nat} (bound value : SerializedNat n)
      (positive : SerializedPositiveEvidence n) : SerializedTerm n
  | lambda {n : Nat} (identity domainName binderInfo : String) (levels : List String)
      (body : SerializedTerm (n + 1)) : SerializedTerm n
  | application {n : Nat} (function argument : SerializedTerm n)
      (levels : List String) : SerializedTerm n
  | unsupported {n : Nat} (tag : String) : SerializedTerm n
  deriving Repr

structure CheckedTerm (n : Nat) where
  type : DepTypeSyntax n
  term : DepTermSyntax n type

structure StableIdScope (n : Nat) where
  identity : Fin n → String
  resolve : String → Option (Fin n)
  resolves_identity : ∀ index, resolve (identity index) = some index
  resolve_sound : ∀ candidate index, resolve candidate = some index →
    identity index = candidate

theorem stable_scope_identities_injective {n : Nat} (scope : StableIdScope n) :
    Function.Injective scope.identity := by
  intro left right h
  have hResolve := congrArg scope.resolve h
  rw [scope.resolves_identity left, scope.resolves_identity right] at hResolve
  injection hResolve

def extendStableIdScope {n : Nat} (scope : StableIdScope n) (identity : String)
    (fresh : ∀ index, identity ≠ scope.identity index) : StableIdScope (n + 1) where
  identity := fun index => Fin.cases identity (fun oldIndex => scope.identity oldIndex) index
  resolve := fun candidate =>
    if h : candidate = identity then some ⟨0, Nat.zero_lt_succ n⟩
    else (scope.resolve candidate).map Fin.succ
  resolves_identity := by
    intro index
    refine Fin.cases ?_ (fun oldIndex => ?_) index
    · simp
    · simp only [Fin.cases]
      have hNe : scope.identity oldIndex ≠ identity := Ne.symm (fresh oldIndex)
      simp [hNe, scope.resolves_identity]
  resolve_sound := by
    intro candidate index h
    by_cases hNew : candidate = identity
    · subst candidate
      simp only at h
      injection h with hIndex
      subst index
      simp
    · simp only [dite_eq_right hNew, Option.map_eq_some_iff] at h
      obtain ⟨oldIndex, hResolve, hIndex⟩ := h
      have hIdentity := scope.resolve_sound candidate oldIndex hResolve
      subst index
      simpa [StableIdScope.identity] using hIdentity

theorem extendStableIdScope_data_irrel {n : Nat} (scope : StableIdScope n)
    (identity : String) (leftFresh rightFresh :
      ∀ index, identity ≠ scope.identity index) :
    extendStableIdScope scope identity leftFresh =
      extendStableIdScope scope identity rightFresh := by
  rw [StableIdScope.mk.injEq]
  exact ⟨rfl, rfl⟩

def decodeNat {n : Nat} (scope : StableIdScope n) :
    SerializedNat n → Option (NatExpr n)
  | .local identity index =>
      if scope.identity index = identity then some (.var index) else none
  | .literal value typeName dictionaryName levels =>
      if levels = [] ∧
          ((typeName = "" ∧ dictionaryName = "") ∨
            (typeName = "Nat" ∧ dictionaryName = "instOfNatNat"))
      then some (.literal value) else none
  | .successor constantName levels argument => do
      if constantName = "Nat.succ" ∧ levels = [] then pure () else none
      return .successor (← decodeNat scope argument)
  | .add constantName levels left right => do
      if (constantName = "Nat.add" ∧ levels = []) ∨
          (constantName = "HAdd.hAdd" ∧ levels = ["0", "0", "0"])
      then pure () else none
      return .add (← decodeNat scope left) (← decodeNat scope right)

def decodePositive {n : Nat} (scope : StableIdScope n) :
    SerializedPositiveEvidence n → Option (NatExpr n)
  | .natSuccPos constantName levels bound => do
      if constantName = "Nat.succ_pos" ∧ levels = [] then pure () else none
      decodeNat scope bound

def freshExtendedScope {n : Nat} (scope : StableIdScope n) (identity : String) :
    Option (StableIdScope (n + 1)) :=
  if hFresh : scope.resolve identity = none then
    let fresh : ∀ index, identity ≠ scope.identity index := by
      intro index same
      have h := scope.resolves_identity index
      rw [← same] at h
      rw [hFresh] at h
      cases h
    some (extendStableIdScope scope identity fresh)
  else none

def decodeTerm {n : Nat} (scope : StableIdScope n) :
    SerializedTerm n → Option (CheckedTerm n)
  | .natural expression => do
      let expression ← decodeNat scope expression
      pure ⟨.natural, .natural expression⟩
  | .finZero bound value positive => do
      if value != .literal 0 "Nat" "instOfNatNat" [] then none else
      let bound ← decodeNat scope bound
      let positiveBound ← decodePositive scope positive
      if positiveBound != bound then none else
        pure ⟨.finite (.successor bound),
          .finiteZero (.successor bound) (fun environment => Nat.succ_pos
            (evalNatExpr bound environment))⟩
  | .lambda identity domainName binderInfo levels body => do
      if domainName != "Nat" ∨ binderInfo != "default" ∨ levels != [] then none else
        let bodyScope ← freshExtendedScope scope identity
        let body ← decodeTerm bodyScope body
        pure ⟨.piNat body.type, .lamNat body.type body.term⟩
  | .application function (.natural argument) levels => do
      if levels != [] then none else
      let function ← decodeTerm scope function
      let argument ← decodeNat scope argument
      match function with
      | ⟨.piNat codomain, functionTerm⟩ =>
          pure ⟨substituteDepType (instantiateNatSubstitution argument) codomain,
            .appNat codomain functionTerm argument⟩
      | _ => none
  | .application _ _ _ => none
  | .unsupported _ => none

/-- Any successful result is a well-typed intrinsic term by construction. -/
theorem decodeTerm_type_sound {n : Nat} (scope : StableIdScope n)
    (serialized : SerializedTerm n) (checked : CheckedTerm n)
    (_accepted : decodeTerm scope serialized = some checked) :
    ∃ (term : DepTermSyntax n checked.type), term = checked.term :=
  ⟨checked.term, rfl⟩

theorem decodeNat_stable_id_correspondence {n : Nat} (scope : StableIdScope n)
    (index : Fin n) :
    decodeNat scope (.local (scope.identity index) index) = some (.var index) := by
  simp [decodeNat]

theorem decodeNat_resolver_correspondence {n : Nat} (scope : StableIdScope n)
    (identity : String) (index : Fin n)
    (resolved : scope.resolve identity = some index) :
    decodeNat scope (.local identity index) = some (.var index) := by
  have hIdentity := scope.resolve_sound identity index resolved
  simp [decodeNat, hIdentity]

theorem decodeTerm_semantic_substitution {n : Nat} (scope : StableIdScope n)
    (serialized : SerializedTerm n) (checked : CheckedTerm n)
    (_accepted : decodeTerm scope serialized = some checked)
    {m : Nat} (σ : NatSubstitution m n) (environment : NatEnv m) :
    Eq.mp (congrFun (interpretDepTypeSyntax_substitution checked.type σ) environment)
      (evaluateDepTermSyntax (substituteDepTerm σ checked.term) environment) =
        evaluateDepTermSyntax checked.term (interpretNatSubstitution σ environment) :=
  evaluateDepTermSyntax_substitution σ checked.term environment

theorem decodeNat_local_sound {n : Nat} (scope : StableIdScope n)
    (identity : String) (index : Fin n)
    (accepted : decodeNat scope (.local identity index) = some (.var index)) :
    scope.identity index = identity := by
  simp [decodeNat] at accepted
  exact accepted

theorem reject_wrong_nat_dictionary {n : Nat} (scope : StableIdScope n) (value : Nat) :
    decodeNat scope (.literal value "Nat" "instOfNatInt" []) = none := by
  simp [decodeNat]

theorem reject_wrong_universe {n : Nat} (scope : StableIdScope n) (value : Nat) :
    decodeNat scope (.literal value "Nat" "instOfNatNat" ["u"]) = none := by
  simp [decodeNat]

def emptyScope : StableIdScope 0 where
  identity := Fin.elim0
  resolve := fun _ => none
  resolves_identity := by intro index; exact Fin.elim0 index
  resolve_sound := by intro candidate index; exact Fin.elim0 index

def oneBinderScope := extendStableIdScope emptyScope "x"
  (by intro index; exact Fin.elim0 index)

def serializedIdentity : SerializedTerm 0 :=
  .lambda "x" "Nat" "default" []
    (.natural (.local "x" (0 : Fin 1)))

def serializedFinZero : SerializedTerm 0 :=
  .lambda "n" "Nat" "default" []
    (.finZero (.local "n" (0 : Fin 1))
      (.literal 0 "Nat" "instOfNatNat" [])
      (.natSuccPos "Nat.succ_pos" [] (.local "n" (0 : Fin 1))))

example : decodeTerm emptyScope serializedIdentity =
    some ⟨.piNat .natural, .lamNat .natural (.natural (.var 0))⟩ := by
  simp [serializedIdentity, decodeTerm, decodeNat, freshExtendedScope, extendStableIdScope,
    emptyScope]

example : decodeTerm emptyScope serializedFinZero =
    some ⟨.piNat (.finite (.successor (.var 0))),
      .lamNat (.finite (.successor (.var 0)))
        (.finiteZero (.successor (.var 0)) (fun environment => Nat.succ_pos
          (evalNatExpr (.var 0) environment)))⟩ := by
  simp [serializedFinZero, decodeTerm, decodeNat, decodePositive,
    freshExtendedScope, extendStableIdScope, emptyScope]

example : decodeTerm emptyScope
    (.application serializedIdentity
      (.natural (.literal 9 "Nat" "instOfNatNat" [])) []) =
    some ⟨.natural,
      .appNat .natural (.lamNat .natural (.natural (.var 0))) (.literal 9)⟩ := by
  simp [serializedIdentity, decodeTerm, decodeNat, freshExtendedScope, extendStableIdScope,
    substituteDepType, emptyScope]

example : decodeTerm emptyScope
    (.lambda "x" "Fin" "default" []
      (.natural (.local "x" (0 : Fin 1)))) = none := by
  simp [decodeTerm]

example : decodeTerm oneBinderScope
    (.natural (.local "other" (0 : Fin 1))) = none := by
  simp [decodeTerm, decodeNat, oneBinderScope, extendStableIdScope,
    emptyScope]

example : decodeTerm emptyScope
    (.finZero (.literal 2 "Nat" "instOfNatNat" [])
      (.literal 0 "Nat" "instOfNatNat" [])
      (.natSuccPos "Nat.succ_pos" [] (.literal 3 "Nat" "instOfNatNat" []))) = none := by
  simp [decodeTerm, decodeNat, decodePositive]

end Morph.DependentCore.Serialized
