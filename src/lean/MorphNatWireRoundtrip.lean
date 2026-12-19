import MorphSerializedWire

/-!
The checked arithmetic fragment of the production wire compiler. The grammar
contains scoped variables, Nat literals, successor, and addition. The reverse
map emits canonical wire nodes. The forward map uses the production wire
decoder and typed Nat decoder. JSON transport is a separate boundary.
-/

namespace Morph.DependentCore.Serialized.Wire

open Morph.DependentCore Morph.DependentCore.Serialized

def canonicalConst (name : String) : Node := ⟨"const", name, "", 0, [], [], "default"⟩

def canonicalApp (name : String) (args : List Node) : Node :=
  ⟨"app", "", "", 0, [], canonicalConst name :: args, "default"⟩

private theorem flattenApp_const (fuel : Nat) (name : String) :
    flattenApp fuel (canonicalConst name) = (canonicalConst name, []) := by
  cases fuel <;> rfl

private theorem flattenApp_canonicalApp (fuel : Nat) (name : String) (args : List Node) :
    flattenApp (fuel + 1) (canonicalApp name args) = (canonicalConst name, args) := by
  rw [flattenApp]
  change let (head, prior) := flattenApp fuel (canonicalConst name)
         (head, prior ++ args) = (canonicalConst name, args)
  rw [flattenApp_const]
  rfl

def encodeNatNode (scope : StableIdScope n) : NatExpr n → Node
  | .var index => ⟨"local", "", scope.identity index, 0, [], [], "default"⟩
  | .literal value => ⟨"nat", "", "", value, [], [], "default"⟩
  | .successor e => canonicalApp "Nat.succ" [encodeNatNode scope e]
  | .add l r => canonicalApp "Nat.add" [encodeNatNode scope l, encodeNatNode scope r]

def encodeNatSyntax (scope : StableIdScope n) : NatExpr n → SerializedNat n
  | .var index => .local (scope.identity index) index
  | .literal value => .literal value "" "" []
  | .successor e => .successor "Nat.succ" [] (encodeNatSyntax scope e)
  | .add l r => .add "Nat.add" [] (encodeNatSyntax scope l) (encodeNatSyntax scope r)

/-- The fuel needed by the production arithmetic decoder for a canonical node. -/
def natWireDepth : NatExpr n → Nat
  | .var _ | .literal _ => 1
  | .successor e => natWireDepth e + 1
  | .add l r => max (natWireDepth l) (natWireDepth r) + 1

theorem natWireDepth_pos (e : NatExpr n) : 0 < natWireDepth e := by
  cases e <;> simp [natWireDepth]

theorem wireNatToSyntax_encode (scope : StableIdScope n) (e : NatExpr n)
    (fuel : Nat) (enough : natWireDepth e ≤ fuel) :
    wireNatToSyntax fuel scope (encodeNatNode scope e) = some (encodeNatSyntax scope e) := by
  induction e generalizing fuel with
  | var index =>
    cases fuel with
    | zero => simp [natWireDepth] at enough
    | succ fuel =>
      simp [wireNatToSyntax, encodeNatNode, cleanLocal, resolveLocal,
        scope.resolves_identity, encodeNatSyntax]
  | literal value =>
    cases fuel with
    | zero => simp [natWireDepth] at enough
    | succ fuel =>
      simp [wireNatToSyntax, encodeNatNode, cleanLocal, cleanNatLiteral, encodeNatSyntax]
  | successor e ih =>
    have hp := natWireDepth_pos e
    have h := enough
    simp only [natWireDepth] at h
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 + 1 := ⟨fuel - 2, by omega⟩
    have step := ih (fuel + 1) (by omega)
    rw [wireNatToSyntax, encodeNatNode]
    rw [show wireOfNatLiteral (fuel + 1)
        (canonicalApp "Nat.succ" [encodeNatNode scope e]) = none by
      simp [wireOfNatLiteral, flattenApp_canonicalApp, cleanConst, canonicalConst]]
    rw [flattenApp_canonicalApp]
    simp [canonicalApp, canonicalConst, cleanLocal, cleanNatLiteral, cleanConst, step, encodeNatSyntax]
  | add l r ihl ihr =>
    have hp := natWireDepth_pos l
    have h := enough
    simp only [natWireDepth] at h
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 + 1 := ⟨fuel - 2, by omega⟩
    have hMax : max (natWireDepth l) (natWireDepth r) ≤ fuel + 1 := by omega
    have hL := ihl (fuel + 1) (Nat.le_trans (Nat.le_max_left ..) hMax)
    have hR := ihr (fuel + 1) (Nat.le_trans (Nat.le_max_right ..) hMax)
    rw [wireNatToSyntax, encodeNatNode]
    rw [show wireOfNatLiteral (fuel + 1)
        (canonicalApp "Nat.add" [encodeNatNode scope l, encodeNatNode scope r]) = none by
      simp [wireOfNatLiteral, flattenApp_canonicalApp, cleanConst, canonicalConst]]
    rw [flattenApp_canonicalApp]
    simp [canonicalApp, canonicalConst, cleanLocal, cleanNatLiteral, cleanConst,
      hL, hR, encodeNatSyntax]

theorem decodeNat_encode (scope : StableIdScope n) (e : NatExpr n) :
    decodeNat scope (encodeNatSyntax scope e) = some e := by
  induction e with
  | var index => simp [encodeNatSyntax, decodeNat]
  | literal value => simp [encodeNatSyntax, decodeNat]
  | successor e ih => simp [encodeNatSyntax, decodeNat, ih]
  | add l r ihl ihr => simp [encodeNatSyntax, decodeNat, ihl, ihr]

def targetNatSlots : NatExpr n → List (Fin n)
  | .var i => [i]
  | .literal _ => []
  | .successor e => targetNatSlots e
  | .add l r => targetNatSlots l ++ targetNatSlots r

def sourceNatUses : SerializedNat n → List (String × Fin n)
  | .local id i => [(id, i)]
  | .literal .. => []
  | .successor _ _ e => sourceNatUses e
  | .add _ _ l r => sourceNatUses l ++ sourceNatUses r

/-- A structural law: decoding preserves the order and multiplicity of local
occurrences. The scope recovers each source identity from its checked slot. -/
theorem decodeNat_preserves_uses (scope : StableIdScope n) (source : SerializedNat n)
    (e : NatExpr n) (accepted : decodeNat scope source = some e) :
    sourceNatUses source = (targetNatSlots e).map (fun i => (scope.identity i, i)) := by
  induction source generalizing e with
  | «local» identity index =>
    by_cases h : scope.identity index = identity
    · have eq : NatExpr.var index = e := by simpa [decodeNat, h] using accepted
      subst e
      simp [sourceNatUses, targetNatSlots, h]
    · simp [decodeNat, h] at accepted
  | literal value typeName dictionaryName levels =>
    simp only [decodeNat] at accepted
    split at accepted
    · cases accepted
      rfl
    · cases accepted
  | successor name levels argument ih =>
    by_cases h : name = "Nat.succ" ∧ levels = []
    · cases hArg : decodeNat scope argument with
      | none => simp [decodeNat, h, hArg] at accepted
      | some arg =>
        have eq : NatExpr.successor arg = e := by simpa [decodeNat, h, hArg] using accepted
        subst e
        exact ih arg hArg
    · simp [decodeNat, h] at accepted
  | add name levels left right ihL ihR =>
    by_cases h : (name = "Nat.add" ∧ levels = []) ∨
        (name = "HAdd.hAdd" ∧ levels = ["0", "0", "0"])
    · cases hL : decodeNat scope left with
      | none => simp [decodeNat, h, hL] at accepted
      | some l =>
        cases hR : decodeNat scope right with
        | none => simp [decodeNat, h, hL, hR] at accepted
        | some r =>
          have eq : NatExpr.add l r = e := by simpa [decodeNat, h, hL, hR] using accepted
          subst e
          simp only [sourceNatUses, targetNatSlots, List.map_append, ihL l hL, ihR r hR]
    · simp [decodeNat, h] at accepted

theorem wireTermToSyntax_encodeNat (scope : StableIdScope n) (e : NatExpr n)
    (fuel : Nat) (enough : natWireDepth e ≤ fuel) :
    wireTermToSyntax (fuel + 1) scope (encodeNatNode scope e) false =
      some (.natural (encodeNatSyntax scope e)) := by
  have parsed := wireNatToSyntax_encode scope e fuel enough
  cases e with
  | var index =>
    rw [wireTermToSyntax]
    change (match wireNatToSyntax fuel scope (encodeNatNode scope (.var index)) with
      | some e => some (SerializedTerm.natural e)
      | none => none) = _
    rw [parsed]
  | literal value =>
    rw [wireTermToSyntax]
    change (match wireNatToSyntax fuel scope (encodeNatNode scope (.literal value)) with
      | some e => some (SerializedTerm.natural e)
      | none => none) = _
    rw [parsed]
  | successor e =>
    have h := natWireDepth_pos e
    simp only [natWireDepth] at enough
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    rw [wireTermToSyntax, encodeNatNode, flattenApp_canonicalApp]
    simp [canonicalApp, canonicalConst]
    change (match wireNatToSyntax (fuel + 1) scope (encodeNatNode scope (.successor e)) with
      | some expression => some (SerializedTerm.natural expression)
      | none => none) = _
    rw [parsed]
  | add l r =>
    simp only [natWireDepth] at enough
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    rw [wireTermToSyntax, encodeNatNode, flattenApp_canonicalApp]
    simp [canonicalApp, canonicalConst]
    change (match wireNatToSyntax (fuel + 1) scope (encodeNatNode scope (.add l r)) with
      | some expression => some (SerializedTerm.natural expression)
      | none => none) = _
    rw [parsed]

/-- Completeness of the actual certificate entry after the parser has
delivered the canonical node. The 511 bound leaves fuel for term dispatch. -/
theorem certifyClosedNat_complete (source : String) (input : ParsedInput) (e : NatExpr 0)
    (parsed : parseInput source = .ok input)
    (nodeEq : input.node = encodeNatNode emptyScope e) (enough : natWireDepth e ≤ 511) :
    certifyClosedWireWithBinding source =
      .ok ⟨input.original, input.node, .natural (encodeNatSyntax emptyScope e),
        ⟨.natural, .natural e⟩⟩ := by
  have dispatched := wireTermToSyntax_encodeNat emptyScope e 511 enough
  simp [certifyClosedWireWithBinding, parsed, nodeEq, dispatched, decodeTerm, decodeNat_encode]

/-- An accepted arithmetic certificate binds the original bytes, the typed
term, its ordered local occurrences, and its denotation. -/
theorem certificate_nat_sound (source : String) (certificate : Certificate)
    (serialized : SerializedNat 0) (accepted : certifyClosedWireWithBinding source = .ok certificate)
    (natural : certificate.sourceTerm = .natural serialized) :
    ∃ e : NatExpr 0,
      certificate.original = source ∧
      certificate.checked = ⟨.natural, .natural e⟩ ∧
      sourceNatUses serialized = (targetNatSlots e).map (fun i => (emptyScope.identity i, i)) ∧
      ∀ env, interpretSerializedNat serialized env = evalNatExpr e env := by
  obtain ⟨_, _, _, _, _, checked⟩ :=
    certificate_binds_checked_pipeline source certificate accepted
  rw [natural] at checked
  cases h : decodeNat emptyScope serialized with
  | none => simp [decodeTerm, h] at checked
  | some e =>
    have typed : certificate.checked = ⟨.natural, .natural e⟩ := by
      simpa [decodeTerm, h] using checked.symm
    exact ⟨e, certificate_binds_original source certificate accepted, typed,
      decodeNat_preserves_uses emptyScope serialized e h,
      fun env => (decodeNat_source_semantics emptyScope serialized e h env).symm⟩

def compileNatNode (fuel : Nat) (scope : StableIdScope n) (node : Node) : Option (NatExpr n) :=
  wireNatToSyntax fuel scope node >>= decodeNat scope

/-- Acceptance exposes a scoped term and preserves the source's value in every
environment. Source interpretation runs on the serialized syntax before decoding. -/
theorem compileNatNode_sound (scope : StableIdScope n) (fuel : Nat) (node : Node)
    (e : NatExpr n) (accepted : compileNatNode fuel scope node = some e) :
    ∃ source, wireNatToSyntax fuel scope node = some source ∧
      ∀ env, interpretSerializedNat source env = evalNatExpr e env := by
  cases h : wireNatToSyntax fuel scope node with
  | none => simp [compileNatNode, h] at accepted
  | some source =>
    have decoded : decodeNat scope source = some e := by simpa [compileNatNode, h] using accepted
    exact ⟨source, rfl, fun env => (decodeNat_source_semantics scope source e decoded env).symm⟩

/-- An exact retraction for every scoped arithmetic term, subject to the
explicit decoder fuel bound. This is stronger than the target semantic round trip. -/
theorem compileNatNode_complete (scope : StableIdScope n) (fuel : Nat) (e : NatExpr n)
    (enough : natWireDepth e ≤ fuel) :
    compileNatNode fuel scope (encodeNatNode scope e) = some e := by
  simp [compileNatNode, wireNatToSyntax_encode scope e fuel enough, decodeNat_encode]

def NatTargetEquiv (l r : NatExpr n) : Prop :=
  ∀ env, evalNatExpr l env = evalNatExpr r env

/-- Wire equivalence for successful arithmetic parses, comparing evaluations
in the same scope. Different encodings and decoder budgets are permitted. -/
def NatSourceEquiv (scope : StableIdScope n) (leftFuel rightFuel : Nat)
    (left right : Node) : Prop :=
  ∃ leftSource rightSource,
    wireNatToSyntax leftFuel scope left = some leftSource ∧
    wireNatToSyntax rightFuel scope right = some rightSource ∧
    ∀ env, interpretSerializedNat leftSource env = interpretSerializedNat rightSource env

theorem targetNat_roundtrip (scope : StableIdScope n) (fuel : Nat) (e : NatExpr n)
    (enough : natWireDepth e ≤ fuel) :
    ∃ rebuilt, compileNatNode fuel scope (encodeNatNode scope e) = some rebuilt ∧
      NatTargetEquiv rebuilt e :=
  ⟨e, compileNatNode_complete scope fuel e enough, fun _ => rfl⟩

theorem sourceNat_roundtrip (scope : StableIdScope n) (fuel : Nat) (node : Node)
    (e : NatExpr n) (accepted : compileNatNode fuel scope node = some e) :
    NatSourceEquiv scope fuel (natWireDepth e) node (encodeNatNode scope e) := by
  obtain ⟨source, parsed, semantics⟩ := compileNatNode_sound scope fuel node e accepted
  refine ⟨source, encodeNatSyntax scope e, parsed,
    wireNatToSyntax_encode scope e _ (Nat.le_refl _), fun env => ?_⟩
  exact (semantics env).trans
    (decodeNat_source_semantics scope (encodeNatSyntax scope e) e (decodeNat_encode scope e) env)

end Morph.DependentCore.Serialized.Wire
