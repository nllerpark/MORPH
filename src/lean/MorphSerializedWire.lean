import Lean
import MorphSerializedDependent

/-!
# Canonical JSON wire boundary for serialized Lean expression nodes

The decoder accepts the exact seven-field `LeanExprSyntaxNode` JSON schema.
Inputs must be canonical compact JSON. Comparing Lean's reserialization with
the original bytes rejects duplicate object keys, alternate encodings and
whitespace before the syntax is admitted to the typed checker.
-/

namespace Morph.DependentCore.Serialized.Wire

open Lean
open Morph.DependentCore
open Morph.DependentCore.Serialized

structure Node where
  kind : String
  name : String
  localId : String
  value : Nat
  levels : List String
  children : List Node
  binderInfo : String
  deriving Repr

def field (json : Json) (key : String) : Except String Json :=
  json.getObjVal? key

def fieldString (json : Json) (key : String) : Except String String := do
  let value ← field json key
  value.getStr?

def fieldNat (json : Json) (key : String) : Except String Nat := do
  let value ← field json key
  value.getNat?

def fieldStrings (json : Json) (key : String) : Except String (List String) := do
  let value ← field json key
  let values ← value.getArr?
  values.toList.mapM Json.getStr?

def validShape : Nat → Node → Bool
  | 0, _ => false
  | fuel + 1, node =>
  let count := node.children.length
  let arityOK := match node.kind with
    | "local" | "const" | "nat" | "sort" => count == 0
    | "proj" => count == 1
    | "lam" | "forall" => count == 2
    | "let" => count == 3
    | "app" => count >= 2
    | _ => false
  let localOK := node.kind != "local" ||
    (!node.localId.isEmpty && node.name.isEmpty && node.levels.isEmpty)
  let constOK := node.kind != "const" ||
    (!node.name.isEmpty && node.localId.isEmpty)
  let natOK := node.kind != "nat" ||
    (node.name.isEmpty && node.localId.isEmpty && node.value >= 0)
  let binderOK := !(node.kind == "lam" || node.kind == "forall") ||
    (node.binderInfo == "default" || node.binderInfo == "implicit" ||
      node.binderInfo == "strictImplicit" || node.binderInfo == "instImplicit")
  let namedBinderOK := !(node.kind == "lam" || node.kind == "forall" ||
      node.kind == "let") || !node.name.isEmpty
  arityOK && localOK && constOK && natOK && binderOK && namedBinderOK &&
    node.children.all (validShape fuel)

def decodeNode : Nat → Json → Except String Node
  | 0, _ => throw "serialized syntax exceeds the decoder depth bound"
  | fuel + 1, json => do
      let object ← json.getObj?
      let keys := object.toList.map Prod.fst
      let expected := ["binder_info", "children", "kind", "levels", "local_id", "name", "value"]
      if keys != expected then throw "serialized node fields are missing, duplicated, or unknown"
      let rawChildren ← field json "children"
      let rawChildren ← rawChildren.getArr?
      let children ← rawChildren.toList.mapM (decodeNode fuel)
      let kind ← fieldString json "kind"
      let name ← fieldString json "name"
      let localId ← fieldString json "local_id"
      let value ← fieldNat json "value"
      let levels ← fieldStrings json "levels"
      let binderInfo ← fieldString json "binder_info"
      let node : Node := {
        kind := kind
        name := name
        localId := localId
        value := value
        levels := levels
        children := children
        binderInfo := binderInfo
      }
      if !validShape fuel node then throw "serialized node has an invalid shape"
      return node

def parseCanonicalNode (source : String) : Except String Node := do
  let json ← Json.parse source
  if json.compress != source then throw "serialized JSON is not canonical"
  decodeNode 512 json

structure ParsedInput where
  original : String
  node : Node

def parseInput (source : String) : Except String ParsedInput := do
  let node ← parseCanonicalNode source
  pure ⟨source, node⟩

def cleanConst (node : Node) (name : String) (levels : List String := []) : Bool :=
  node.kind == "const" && node.name == name && node.levels == levels &&
    node.localId.isEmpty && node.value == 0 && node.children.isEmpty &&
    node.binderInfo == "default"

def cleanLocal (node : Node) : Bool :=
  node.kind == "local" && node.name.isEmpty && node.value == 0 &&
    node.levels.isEmpty && node.children.isEmpty && node.binderInfo == "default"

def cleanNatLiteral (node : Node) : Bool :=
  node.kind == "nat" && node.name.isEmpty && node.localId.isEmpty &&
    node.levels.isEmpty && node.children.isEmpty && node.binderInfo == "default"

def flattenApp : Nat → Node → Node × List Node
  | 0, node => (node, [])
  | fuel + 1, node =>
      if node.kind != "app" || node.binderInfo != "default" ||
          !node.name.isEmpty || !node.localId.isEmpty || node.value != 0 ||
          !node.levels.isEmpty then (node, [])
      else match node.children with
        | [] => (node, [])
        | head :: arguments =>
            let (root, priorArguments) := flattenApp fuel head
            (root, priorArguments ++ arguments)

def resolveLocal {n : Nat} (scope : StableIdScope n) (identity : String) :
    Option (Fin n) := scope.resolve identity

def wireOfNatLiteral (fuel : Nat) (node : Node) : Option Nat :=
  let (head, arguments) := flattenApp fuel node
  if !(cleanConst head "OfNat.ofNat" ["0"] && arguments.length == 3) then none
  else match arguments with
    | [typeNode, valueNode, dictionaryNode] =>
        let (dictionaryHead, dictionaryArguments) := flattenApp fuel dictionaryNode
        if cleanConst typeNode "Nat" && cleanNatLiteral valueNode &&
            cleanConst dictionaryHead "instOfNatNat" && dictionaryArguments.length == 1 then
          match dictionaryArguments with
          | [dictionaryValue] =>
              if cleanNatLiteral dictionaryValue && dictionaryValue.value == valueNode.value then
                some valueNode.value
              else none
          | _ => none
        else none
    | _ => none

def wireZeroLiteral (fuel : Nat) (node : Node) : Bool :=
  wireOfNatLiteral fuel node == some 0

def wireIsNatHAddInst (fuel : Nat) (node : Node) : Bool :=
  let (head, arguments) := flattenApp fuel node
  if !(cleanConst head "instHAdd" ["0"] && arguments.length == 2) then false
  else match arguments with
    | [typeNode, addInstNode] =>
        cleanConst typeNode "Nat" && cleanConst addInstNode "instAddNat"
    | _ => false

def wireNatToSyntax : Nat → {n : Nat} → StableIdScope n → Node →
    Option (SerializedNat n)
  | 0, _, _, _ => none
  | fuel + 1, _, scope, node =>
      if cleanLocal node then
        match resolveLocal scope node.localId with
        | some index =>
            if scope.identity index == node.localId then
              some (.local node.localId index)
            else none
        | none => none
      else if cleanNatLiteral node then
        some (.literal node.value "" "" [])
      else if node.kind == "app" then
        match wireOfNatLiteral fuel node with
        | some value => some (.literal value "Nat" "instOfNatNat" [])
        | none =>
            let (head, arguments) := flattenApp fuel node
            if cleanConst head "Nat.succ" && arguments.length == 1 then
              match arguments with
              | [argument] => (wireNatToSyntax fuel scope argument).map
                  (.successor "Nat.succ" [] ·)
              | _ => none
            else if cleanConst head "Nat.add" && arguments.length == 2 then
              match arguments with
              | [left, right] => do
                  let left ← wireNatToSyntax fuel scope left
                  let right ← wireNatToSyntax fuel scope right
                  pure (.add "Nat.add" [] left right)
              | _ => none
            else if cleanConst head "HAdd.hAdd" ["0", "0", "0"] && arguments.length == 6 then
              match arguments with
              | [t1, t2, t3, instNode, left, right] =>
                  if cleanConst t1 "Nat" && cleanConst t2 "Nat" && cleanConst t3 "Nat" &&
                      wireIsNatHAddInst fuel instNode then do
                    let left ← wireNatToSyntax fuel scope left
                    let right ← wireNatToSyntax fuel scope right
                    pure (.add "HAdd.hAdd" ["0", "0", "0"] left right)
                  else none
              | _ => none
            else none
      else none

def wireTermToSyntax : Nat → {n : Nat} → StableIdScope n → Node →
    Bool → Option (SerializedTerm n)
  | 0, _, _, _, _ => none
  | fuel + 1, _, scope, node, allowFinResult =>
      if node.kind == "lam" && node.children.length == 2 then
        match node.children with
        | [domain, body] =>
            if node.binderInfo != "default" || !node.levels.isEmpty ||
                !node.localId.isEmpty || node.value != 0 ||
                !cleanConst domain "Nat" then none
            else if hFresh : scope.resolve node.name = none then
              let fresh : ∀ index, node.name ≠ scope.identity index := by
                intro index same
                have h := scope.resolves_identity index
                rw [← same] at h
                rw [hFresh] at h
                cases h
              let bodyScope := extendStableIdScope scope node.name fresh
              (wireTermToSyntax fuel bodyScope body true).map
                (.lambda node.name "Nat" "default" [] ·)
            else none
        | _ => none
      else if node.kind == "app" then
        let (head, arguments) := flattenApp fuel node
        if cleanConst head "Fin.mk" && allowFinResult && arguments.length == 3 then
          match arguments with
          | [boundNode, valueNode, proofNode] =>
              let (boundHead, boundArguments) := flattenApp fuel boundNode
              let (proofHead, proofArguments) := flattenApp fuel proofNode
              if !cleanConst boundHead "Nat.succ" || boundArguments.length != 1 ||
                  !cleanConst proofHead "Nat.succ_pos" || proofArguments.length != 1 ||
                  !wireZeroLiteral fuel valueNode then none
              else match boundArguments, proofArguments with
                | [boundArg], [proofArg] => do
                    let bound ← wireNatToSyntax fuel scope boundArg
                    let proofBound ← wireNatToSyntax fuel scope proofArg
                    if hBound : proofBound = bound then
                      pure (.finZero bound (.literal 0 "Nat" "instOfNatNat" [])
                        (.natSuccPos "Nat.succ_pos" [] bound))
                    else none
                | _, _ => none
          | _ => none
        else if head.kind != "const" && arguments.length == 1 then
          match arguments with
          | [argument] => do
              let function ← wireTermToSyntax fuel scope head false
              let argument ← wireTermToSyntax fuel scope argument false
              pure (.application function argument [])
          | _ => none
        else match wireNatToSyntax fuel scope node with
          | some expression => some (.natural expression)
          | none => none
      else match wireNatToSyntax fuel scope node with
        | some expression => some (.natural expression)
        | none => none

/-- A proof argument cannot change the value of a nondependent function. -/
theorem proof_parameter_invariance {P : Prop} {α : Sort u}
    (f : P → α) (p q : P) : f p = f q := by
  rfl

/-- The corresponding dependent statement uses heterogeneous equality. -/
theorem dependent_proof_invariance {P : Prop} {F : P → Sort u}
    (f : (p : P) → F p) (p q : P) : HEq (f p) (f q) := by
  rfl

/-- Proof replacement is conservative only at the same dependent proposition.
    This lemma does not authorize arbitrary serialized proof constants. -/
theorem finZero_proof_replacement (n : Nat) (h : 0 < Nat.succ n) :
    (⟨0, h⟩ : Fin (Nat.succ n)) = ⟨0, Nat.succ_pos n⟩ := by
  rfl

structure Certificate where
  original : String
  node : Node
  sourceTerm : SerializedTerm 0
  checked : CheckedTerm 0

def certifyClosedWireWithBinding (source : String) : Except String Certificate :=
  match parseInput source with
  | .error error => .error error
  | .ok input =>
      match wireTermToSyntax 512 emptyScope input.node false with
      | none => .error "serialized expression is outside the closed Nat/Fin/Pi fragment"
      | some sourceTerm =>
          match decodeTerm emptyScope sourceTerm with
          | none => .error "serialized expression failed the intrinsic Nat/Fin/Pi checker"
          | some checked => .ok ⟨input.original, input.node, sourceTerm, checked⟩

theorem certificate_binds_checked_pipeline (source : String) (certificate : Certificate)
    (accepted : certifyClosedWireWithBinding source = .ok certificate) :
    ∃ input : ParsedInput,
      parseInput source = .ok input ∧ input.node = certificate.node ∧
      input.original = certificate.original ∧
      wireTermToSyntax 512 emptyScope certificate.node false = some certificate.sourceTerm ∧
      decodeTerm emptyScope certificate.sourceTerm = some certificate.checked := by
  simp only [certifyClosedWireWithBinding] at accepted
  cases h : parseInput source with
  | error error => simp [h] at accepted
  | ok input =>
      simp [h] at accepted
      cases hTerm : wireTermToSyntax 512 emptyScope input.node false with
      | none => simp [hTerm] at accepted
      | some sourceTerm =>
          cases hChecked : decodeTerm emptyScope sourceTerm with
          | none => simp [hTerm, hChecked] at accepted
          | some checked =>
              simp [hTerm, hChecked] at accepted
              cases accepted
              exact ⟨input, rfl, rfl, rfl, hTerm, hChecked⟩

def eraseSerializedNat {n : Nat} : SerializedNat n → NatExpr n
  | .local _ index => .var index
  | .literal value _ _ _ => .literal value
  | .successor _ _ argument => .successor (eraseSerializedNat argument)
  | .add _ _ left right => .add (eraseSerializedNat left) (eraseSerializedNat right)

def interpretSerializedNat {n : Nat} (expression : SerializedNat n) :
    NatEnv n → Nat := fun environment =>
  evalNatExpr (eraseSerializedNat expression) environment

theorem decodeNat_erasure {n : Nat} (scope : StableIdScope n)
    (expression : SerializedNat n) (decoded : NatExpr n)
    (accepted : decodeNat scope expression = some decoded) :
    decoded = eraseSerializedNat expression := by
  induction expression generalizing decoded with
  | «local» identity index =>
      simp only [decodeNat] at accepted
      split at accepted
      · cases accepted
        rfl
      · cases accepted
  | literal value typeName dictionaryName levels =>
      simp only [decodeNat] at accepted
      split at accepted
      · cases accepted
        rfl
      · cases accepted
  | successor name levels argument ih =>
      simp only [decodeNat] at accepted
      split at accepted
      · cases hChild : decodeNat scope argument with
        | none => simp [hChild] at accepted
        | some child =>
            simp [hChild] at accepted
            cases accepted
            simp [eraseSerializedNat, ih child hChild]
      · cases accepted
  | add name levels left right ihLeft ihRight =>
      simp only [decodeNat] at accepted
      split at accepted
      · cases hLeft : decodeNat scope left with
        | none => simp [hLeft] at accepted
        | some leftDecoded =>
          cases hRight : decodeNat scope right with
          | none => simp [hLeft, hRight] at accepted
          | some rightDecoded =>
              simp [hLeft, hRight] at accepted
              cases accepted
              simp [eraseSerializedNat, ihLeft leftDecoded hLeft,
                ihRight rightDecoded hRight]
      · cases accepted

theorem interpretSerializedNat_eq_eval {n : Nat} (expression : SerializedNat n)
    (environment : NatEnv n) :
    interpretSerializedNat expression environment =
      evalNatExpr (eraseSerializedNat expression) environment := rfl

theorem decodeNat_source_semantics {n : Nat} (scope : StableIdScope n)
    (expression : SerializedNat n) (decoded : NatExpr n)
    (accepted : decodeNat scope expression = some decoded) (environment : NatEnv n) :
    evalNatExpr decoded environment = interpretSerializedNat expression environment := by
  rw [decodeNat_erasure scope expression decoded accepted]
  rfl

theorem decodePositive_erasure {n : Nat} (scope : StableIdScope n)
    (evidence : SerializedPositiveEvidence n) (decoded : NatExpr n)
    (accepted : decodePositive scope evidence = some decoded) :
    decoded = match evidence with
      | .natSuccPos _ _ bound => eraseSerializedNat bound := by
  cases evidence with
  | natSuccPos constantName levels bound =>
      simp only [decodePositive] at accepted
      split at accepted
      · exact decodeNat_erasure scope bound decoded accepted
      · cases accepted

theorem decodeTerm_application_shape {n : Nat} (scope : StableIdScope n)
    (function : SerializedTerm n) (argument : SerializedNat n)
    (checked : CheckedTerm n)
    (accepted : decodeTerm scope
      (.application function (.natural argument) []) = some checked) :
    ∃ (codomain : DepTypeSyntax (n + 1))
      (functionTerm : DepTermSyntax n (.piNat codomain))
      (argumentExpr : NatExpr n),
      decodeTerm scope function = some ⟨.piNat codomain, functionTerm⟩ ∧
      decodeNat scope argument = some argumentExpr ∧
      checked = ⟨substituteDepType (instantiateNatSubstitution argumentExpr) codomain,
        .appNat codomain functionTerm argumentExpr⟩ := by
  cases hFunction : decodeTerm scope function with
  | none => simp [decodeTerm, hFunction] at accepted
  | some functionChecked =>
      cases hArgument : decodeNat scope argument with
      | none => simp [decodeTerm, hFunction, hArgument] at accepted
      | some argumentExpr =>
          cases functionChecked with
          | mk functionType functionTerm =>
              cases functionType with
              | natural => simp [decodeTerm, hFunction, hArgument] at accepted
              | finite index => simp [decodeTerm, hFunction, hArgument] at accepted
              | piNat codomain =>
                  simp [decodeTerm, hFunction, hArgument] at accepted
                  cases accepted
                  exact ⟨codomain, functionTerm, argumentExpr,
                    rfl, rfl, rfl⟩

abbrev SourceDenotation (n : Nat) :=
  Σ type : DepTypeSyntax n,
    Tm (NatEnv n) (interpretDepTypeSyntax type)

def interpretSerializedSource : {n : Nat} → SerializedTerm n →
    Option (SourceDenotation n)
  | _, .natural expression =>
      some ⟨.natural, interpretSerializedNat expression⟩
  | _, .finZero bound value positive =>
      match value, positive with
      | .literal 0 "Nat" "instOfNatNat" [], .natSuccPos "Nat.succ_pos" [] proofBound =>
          if _hBound : eraseSerializedNat proofBound = eraseSerializedNat bound then
            let index := NatExpr.successor (eraseSerializedNat bound)
            some ⟨.finite index, fun environment =>
              ⟨0, Nat.succ_pos (interpretSerializedNat bound environment)⟩⟩
          else none
      | _, _ => none
  | _, .lambda _ domainName binderInfo levels body =>
      if domainName != "Nat" || binderInfo != "default" || levels != [] then none else
      match interpretSerializedSource body with
      | some ⟨bodyType, bodyValue⟩ =>
          some ⟨.piNat bodyType, fun environment value =>
            bodyValue (extendNatEnv environment value)⟩
      | none => none
  | _, .application function (.natural argument) levels =>
      if levels != [] then none else
      match interpretSerializedSource function with
      | some ⟨.piNat codomain, functionValue⟩ =>
          let argumentExpr := eraseSerializedNat argument
          let resultType := substituteDepType
            (instantiateNatSubstitution argumentExpr) codomain
          some ⟨resultType, fun environment =>
            Eq.mp (interpretApplicationCodomain codomain argumentExpr environment).symm
              (functionValue environment (interpretSerializedNat argument environment))⟩
      | _ => none
  | _, .application _ _ _ => none
  | _, .unsupported _ => none

theorem interpretSerializedSource_lambda_congr {n : Nat}
    (identity : String) (body : SerializedTerm (n + 1))
    (bodyType : DepTypeSyntax (n + 1))
    (bodyTerm : DepTermSyntax (n + 1) bodyType)
    (bodySemantics : interpretSerializedSource body =
      some ⟨bodyType, evaluateDepTermSyntax bodyTerm⟩) :
    interpretSerializedSource (.lambda identity "Nat" "default" [] body) =
      some ⟨.piNat bodyType,
        evaluateDepTermSyntax (.lamNat bodyType bodyTerm)⟩ := by
  simp only [interpretSerializedSource, bodySemantics, evaluateDepTermSyntax]
  congr 1

theorem interpretSerializedSource_application_congr {n : Nat}
    (function : SerializedTerm n) (argument : SerializedNat n)
    (codomain : DepTypeSyntax (n + 1))
    (functionTerm : DepTermSyntax n (.piNat codomain))
    (functionSemantics : interpretSerializedSource function =
      some ⟨.piNat codomain, evaluateDepTermSyntax functionTerm⟩) :
    interpretSerializedSource (.application function (.natural argument) []) =
      some ⟨substituteDepType (instantiateNatSubstitution
          (eraseSerializedNat argument)) codomain,
        evaluateDepTermSyntax (.appNat codomain functionTerm
          (eraseSerializedNat argument))⟩ := by
  simp [interpretSerializedSource, functionSemantics,
    interpretSerializedNat, evaluateDepTermSyntax]

example : interpretSerializedSource serializedIdentity =
    some ⟨.piNat .natural,
      evaluateDepTermSyntax (.lamNat .natural (.natural (.var 0)))⟩ := by
  simp only [serializedIdentity, interpretSerializedSource,
    interpretSerializedNat, eraseSerializedNat, evaluateDepTermSyntax]
  congr 1

example : interpretSerializedSource serializedFinZero =
    some ⟨.piNat (.finite (.successor (.var 0))),
      evaluateDepTermSyntax
        (.lamNat (.finite (.successor (.var 0)))
          (.finiteZero (.successor (.var 0))
            (fun environment => Nat.succ_pos (environment ⟨0, by decide⟩))))⟩ := by
  simp only [serializedFinZero, interpretSerializedSource,
    eraseSerializedNat, evaluateDepTermSyntax]
  congr 1

def serializedIdentityAtNine : SerializedTerm 0 :=
  .application serializedIdentity
    (.natural (.literal 9 "" "" [])) []

def serializedFinZeroAtTwo : SerializedTerm 0 :=
  .application serializedFinZero (.natural (.literal 2 "" "" [])) []

example : interpretSerializedSource serializedIdentityAtNine =
    some ⟨.natural,
      evaluateDepTermSyntax
        (.appNat .natural (.lamNat .natural (.natural (.var 0))) (.literal 9))⟩ := by
  simp only [serializedIdentityAtNine, serializedIdentity,
    interpretSerializedSource, interpretSerializedNat, eraseSerializedNat,
    evaluateDepTermSyntax]
  congr 1

example : decodeTerm emptyScope serializedFinZeroAtTwo =
    some ⟨.finite (.successor (.literal 2)),
      .appNat (.finite (.successor (.var 0)))
        (.lamNat (.finite (.successor (.var 0)))
          (.finiteZero (.successor (.var 0))
            (fun environment => Nat.succ_pos (environment ⟨0, by decide⟩))))
        (.literal 2)⟩ := by
  simp [serializedFinZeroAtTwo, serializedFinZero, decodeTerm, decodeNat,
    decodePositive, freshExtendedScope, extendStableIdScope, emptyScope,
    substituteDepType, instantiateNatSubstitution,
    substituteNatExpr] <;> rfl

theorem interpretSerializedSource_natural_of_accepted {n : Nat}
    (scope : StableIdScope n) (expression : SerializedNat n)
    (checked : CheckedTerm n)
    (accepted : decodeTerm scope (.natural expression) = some checked) :
    interpretSerializedSource (.natural expression) =
      some ⟨checked.type, evaluateDepTermSyntax checked.term⟩ := by
  simp only [decodeTerm] at accepted
  cases hExpression : decodeNat scope expression with
  | none => simp [hExpression] at accepted
  | some decoded =>
      simp only [hExpression] at accepted
      cases accepted
      rw [decodeNat_erasure scope expression decoded hExpression]
      rfl

theorem interpretSerializedSource_finZero_of_accepted {n : Nat}
    (scope : StableIdScope n) (bound value : SerializedNat n)
    (positive : SerializedPositiveEvidence n) (checked : CheckedTerm n)
    (accepted : decodeTerm scope (.finZero bound value positive) = some checked) :
    interpretSerializedSource (.finZero bound value positive) =
      some ⟨checked.type, evaluateDepTermSyntax checked.term⟩ := by
  by_cases hValue : value = .literal 0 "Nat" "instOfNatNat" []
  · subst value
    cases hBound : decodeNat scope bound with
    | none => simp [decodeTerm, hBound] at accepted
    | some decodedBound =>
        cases hPositive : decodePositive scope positive with
        | none => simp [decodeTerm, hBound, hPositive] at accepted
        | some decodedPositive =>
            have hSame : decodedPositive = decodedBound := by
              by_cases h : decodedPositive = decodedBound
              · exact h
              · simp [decodeTerm, hBound, hPositive, h] at accepted
            simp [decodeTerm, hBound, hPositive, hSame] at accepted
            cases accepted
            cases positive with
            | natSuccPos constantName levels proofBound =>
                have hMeta : constantName = "Nat.succ_pos" ∧ levels = [] := by
                  simp only [decodePositive] at hPositive
                  split at hPositive
                  · assumption
                  · cases hPositive
                have hName := hMeta.1
                have hLevels := hMeta.2
                have hPositiveDecode : decodeNat scope proofBound = some decodedPositive := by
                  simpa [decodePositive, hMeta] using hPositive
                have hProofBound : eraseSerializedNat proofBound =
                    eraseSerializedNat bound := by
                  calc
                    _ = decodedPositive :=
                      (decodeNat_erasure scope proofBound decodedPositive hPositiveDecode).symm
                    _ = decodedBound := hSame
                    _ = _ := decodeNat_erasure scope bound decodedBound hBound
                simp only [interpretSerializedSource, hName, hLevels, hProofBound]
                have hIndex : eraseSerializedNat bound = decodedBound :=
                  (decodeNat_erasure scope bound decodedBound hBound).symm
                cases hIndex
                rfl
  · simp [decodeTerm, hValue] at accepted

theorem interpretSerializedSource_of_accepted {n : Nat}
    (scope : StableIdScope n) (source : SerializedTerm n)
    (checked : CheckedTerm n)
    (accepted : decodeTerm scope source = some checked) :
    interpretSerializedSource source =
      some ⟨checked.type, evaluateDepTermSyntax checked.term⟩ := by
  induction source with
  | natural expression =>
      exact interpretSerializedSource_natural_of_accepted scope expression checked accepted
  | finZero bound value positive =>
      exact interpretSerializedSource_finZero_of_accepted scope bound value positive checked accepted
  | lambda identity domainName binderInfo levels body ih =>
      by_cases hMeta : domainName = "Nat" ∧ binderInfo = "default" ∧ levels = []
      · cases hScope : freshExtendedScope scope identity with
        | none => simp [decodeTerm, hMeta, hScope] at accepted
        | some bodyScope =>
            cases hBody : decodeTerm bodyScope body with
            | none => simp [decodeTerm, hMeta, hScope, hBody] at accepted
            | some bodyChecked =>
                simp [decodeTerm, hMeta, hScope, hBody] at accepted
                cases accepted
                rcases hMeta with ⟨rfl, rfl, rfl⟩
                exact interpretSerializedSource_lambda_congr identity body
                  bodyChecked.type bodyChecked.term (ih bodyScope bodyChecked hBody)
      · simp [decodeTerm, hMeta] at accepted
  | application function argument levels ihFunction ihArgument =>
      cases argument with
      | natural argument =>
          by_cases hLevels : levels = []
          · have hAccepted : decodeTerm scope
                (.application function (.natural argument) []) = some checked := by
              simpa [hLevels] using accepted
            obtain ⟨codomain, functionTerm, argumentExpr, hFunction, hArgument, hChecked⟩ :=
              decodeTerm_application_shape scope function argument checked hAccepted
            rw [hLevels]
            rw [hChecked]
            rw [decodeNat_erasure scope argument argumentExpr hArgument]
            exact interpretSerializedSource_application_congr function argument
              codomain functionTerm (ihFunction scope ⟨.piNat codomain, functionTerm⟩ hFunction)
          · simp [decodeTerm, hLevels] at accepted
      | finZero bound value positive => simp [decodeTerm] at accepted
      | lambda identity domainName binderInfo levels body => simp [decodeTerm] at accepted
      | application function argument levels => simp [decodeTerm] at accepted
      | unsupported tag => simp [decodeTerm] at accepted
  | unsupported tag => simp [decodeTerm] at accepted

theorem certificate_source_semantics (source : String) (certificate : Certificate)
    (accepted : certifyClosedWireWithBinding source = .ok certificate) :
    interpretSerializedSource certificate.sourceTerm =
      some ⟨certificate.checked.type,
        evaluateDepTermSyntax certificate.checked.term⟩ := by
  obtain ⟨_, _, _, _, _, hDecoded⟩ :=
    certificate_binds_checked_pipeline source certificate accepted
  exact interpretSerializedSource_of_accepted emptyScope certificate.sourceTerm
    certificate.checked hDecoded

def serializedFinZeroAtTwoChecked : CheckedTerm 0 :=
  ⟨substituteDepType (instantiateNatSubstitution (.literal 2))
      (.finite (.successor (.var ⟨0, by decide⟩))),
    .appNat (.finite (.successor (.var ⟨0, by decide⟩)))
      (.lamNat (.finite (.successor (.var ⟨0, by decide⟩)))
        (.finiteZero (.successor (.var ⟨0, by decide⟩))
          (fun environment => Nat.succ_pos (environment ⟨0, by decide⟩))))
      (.literal 2)⟩

example : decodeTerm emptyScope serializedFinZeroAtTwo =
    some serializedFinZeroAtTwoChecked := by
  simp [serializedFinZeroAtTwo, serializedFinZero, decodeTerm, decodeNat,
    decodePositive, freshExtendedScope, extendStableIdScope, emptyScope,
    substituteDepType, instantiateNatSubstitution,
    substituteNatExpr] <;> rfl

example : interpretSerializedSource serializedFinZeroAtTwo =
    some ⟨serializedFinZeroAtTwoChecked.type,
      evaluateDepTermSyntax serializedFinZeroAtTwoChecked.term⟩ := by
  have hDecode : decodeTerm emptyScope serializedFinZeroAtTwo =
      some serializedFinZeroAtTwoChecked := by
    simp [serializedFinZeroAtTwo, serializedFinZero, decodeTerm, decodeNat,
      decodePositive, freshExtendedScope, extendStableIdScope, emptyScope,
      substituteDepType, instantiateNatSubstitution,
      substituteNatExpr]
    rfl
  exact interpretSerializedSource_of_accepted emptyScope serializedFinZeroAtTwo
    serializedFinZeroAtTwoChecked hDecode

example : serializedFinZeroAtTwoChecked.type =
    .finite (.successor (.literal 2)) := by
  simp [serializedFinZeroAtTwoChecked, substituteDepType,
    instantiateNatSubstitution, substituteNatExpr] <;> rfl

theorem parsed_input_binds_original (source : String) (input : ParsedInput)
    (accepted : parseInput source = .ok input) : input.original = source := by
  change Except.map (fun node => ParsedInput.mk source node)
    (parseCanonicalNode source) = .ok input at accepted
  cases h : parseCanonicalNode source with
  | error error =>
      rw [h] at accepted
      cases accepted
  | ok node =>
      rw [h] at accepted
      cases accepted
      rfl

theorem certificate_binds_original (source : String) (certificate : Certificate)
    (accepted : certifyClosedWireWithBinding source = .ok certificate) :
    certificate.original = source := by
  obtain ⟨input, hInput, _, hOriginal, _, _⟩ :=
    certificate_binds_checked_pipeline source certificate accepted
  have hParsed := parsed_input_binds_original source input hInput
  exact hOriginal.symm.trans hParsed

def testLiteralWire : String :=
  "{\"binder_info\":\"default\",\"children\":[],\"kind\":\"nat\",\"levels\":[],\"local_id\":\"\",\"name\":\"\",\"value\":5}"

-- The parser fixtures are also exercised through the actual Lean executable
-- from Python tests, so JSON parser computation is tested rather than
-- postulated as a theorem.
#eval parseCanonicalNode testLiteralWire

def duplicateKeyWire : String :=
  "{\"binder_info\":\"default\",\"children\":[],\"kind\":\"nat\",\"kind\":\"local\",\"levels\":[],\"local_id\":\"\",\"name\":\"\",\"value\":5}"

#eval parseCanonicalNode duplicateKeyWire

def unknownFieldWire : String :=
  "{\"binder_info\":\"default\",\"children\":[],\"extra\":0,\"kind\":\"nat\",\"levels\":[],\"local_id\":\"\",\"name\":\"\",\"value\":5}"

#eval parseCanonicalNode unknownFieldWire

end Morph.DependentCore.Serialized.Wire
