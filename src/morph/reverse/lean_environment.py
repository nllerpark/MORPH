"""Real Lean 4 Environment Extraction via Lean Metaprogramming (`Lean.Environment` / `Lean.Expr`).

Uses the installed Lean 4 compiler (`lake env lean --stdin`) directly to inspect:
- `Lean.Environment` & `Lean.ConstantInfo`
- Elaborated typed `Lean.Expr` trees (NOT pretty-printed strings!)
- Binder info (`default`, `implicit`, `instImplicit`, `strictImplicit`)
- Proof values where accessible (distinguishing opaque/axiom declarations!)
- Exact declaration dependency sets (`type_deps`, `proof_deps`)
- Exact kernel axioms via `Lean.collectAxioms`
- Toolchain & profile provenance

Supports:
- External human-written `.lean` files (non-MORPH Lean source)
- Existing Mathlib modules & declarations (`--module Mathlib... --theorem ...`)
- Existing compiled Lean modules (including MORPH's own Lean library)
- High-throughput batch extraction of many declarations in one Lean process.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from ..env_config import resolve_environment

STANDARD_LEAN_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
FORBIDDEN_AXIOMS = frozenset({"sorryAx"})


@dataclass
class ExtractedDeclaration:
    """Machine-readable elaborated Lean declaration extracted from `Lean.Environment`."""

    name: str
    kind: str  # "theorem" | "defn" | "axiom" | "opaque" | "induct" | "ctor" | "quot" | "rec" | "missing"
    type_expr: dict[str, Any] | None
    type_pp: str
    has_value: bool
    value_expr: dict[str, Any] | None
    normalized_value_expr: dict[str, Any] | None = None
    value_expr_dag: dict[str, Any] | None = None
    proof_expr_hash: str = ""
    value_pp: str | None = None
    type_deps: list[str] = field(default_factory=list)
    proof_deps: list[str] = field(default_factory=list)
    transitive_proof_deps: list[str] = field(default_factory=list)
    axioms: list[str] = field(default_factory=list)
    clean_axioms: bool = False
    is_classical: bool = False
    profile: str = "lean-core"
    toolchain: str = ""
    module_imports: list[str] = field(default_factory=list)
    source_file: str | None = None
    source_snippet: str | None = None
    statement_digest: str = ""
    proof_digest: str = ""
    dependency_digest: str = ""
    type_comparisons: dict[str, dict[str, Any]] = field(default_factory=dict)
    error: str | None = None
    dependency_only: bool = False
    transitive_cache_hits: int = 0
    transitive_cache_misses: int = 0

    @property
    def ok(self) -> bool:
        return (
            self.error is None
            and self.kind != "missing"
            and (self.type_expr is not None or self.dependency_only)
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "kind": self.kind,
            "type_pp": self.type_pp,
            "type_expr": self.type_expr,
            "has_value": self.has_value,
            "value_expr": self.value_expr,
            "normalized_value_expr": self.normalized_value_expr,
            "value_expr_dag": self.value_expr_dag,
            "proof_expr_hash": self.proof_expr_hash,
            "value_pp": self.value_pp,
            "type_deps": list(self.type_deps),
            "proof_deps": list(self.proof_deps),
            "transitive_proof_deps": list(self.transitive_proof_deps),
            "axioms": list(self.axioms),
            "clean_axioms": self.clean_axioms,
            "is_classical": self.is_classical,
            "profile": self.profile,
            "toolchain": self.toolchain,
            "module_imports": list(self.module_imports),
            "source_file": self.source_file,
            "statement_digest": self.statement_digest,
            "proof_digest": self.proof_digest,
            "dependency_digest": self.dependency_digest,
            "type_comparisons": self.type_comparisons,
            "error": self.error,
            "dependency_only": self.dependency_only,
            "transitive_cache_hits": self.transitive_cache_hits,
            "transitive_cache_misses": self.transitive_cache_misses,
        }


# Lean 4 metaprogramming helper injected AFTER user/module code to serialize
# actual elaborated `Lean.Expr`, `ConstantInfo`, dependencies, and axioms to JSON.
_LEAN_EXTRACTOR_META = r'''
section MorphReverseExtractor
open Lean Meta

private def _mEsc (s : String) : String :=
  s.foldl (fun acc c =>
    match c with
    | '\\' => acc ++ "\\\\"
    | '"'  => acc ++ "\\\""
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | _    => acc.push c) ""

private def _mStr (s : String) : String := "\"" ++ _mEsc s ++ "\""

private def _mList (xs : List String) : String :=
  "[" ++ String.intercalate "," xs ++ "]"

private def _mBinderInfo : BinderInfo → String
  | .default        => "default"
  | .implicit       => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit   => "instImplicit"

private partial def _mLevelJson : Level → String
  | .zero => "{\"k\":\"zero\"}"
  | .succ u => "{\"k\":\"succ\",\"of\":" ++ _mLevelJson u ++ "}"
  | .max a b => "{\"k\":\"max\",\"a\":" ++ _mLevelJson a ++ ",\"b\":" ++ _mLevelJson b ++ "}"
  | .imax a b => "{\"k\":\"imax\",\"a\":" ++ _mLevelJson a ++ ",\"b\":" ++ _mLevelJson b ++ "}"
  | .param n => "{\"k\":\"param\",\"n\":" ++ _mStr (toString n) ++ "}"
  | .mvar _ => "{\"k\":\"mvar\"}"

private partial def _mExprJson (e : Expr) (depth : Nat) : String :=
  if depth == 0 then
    "{\"k\":\"depth_limit\"}"
  else
    match e with
    | .bvar idx =>
        "{\"k\":\"bvar\",\"i\":" ++ toString idx ++ "}"
    | .fvar id =>
        "{\"k\":\"fvar\",\"n\":" ++ _mStr (toString id.name) ++ "}"
    | .mvar id =>
        "{\"k\":\"mvar\",\"n\":" ++ _mStr (toString id.name) ++ "}"
    | .sort u =>
        "{\"k\":\"sort\",\"level\":" ++ _mLevelJson u ++ "}"
    | .const n levels =>
        let base := "{\"k\":\"const\",\"n\":" ++ _mStr (toString n)
        if levels.isEmpty then
          base ++ "}"
        else
          base ++ ",\"ls\":[" ++ String.intercalate "," (levels.map _mLevelJson) ++ "]}"
    | .lit (.natVal v) =>
        "{\"k\":\"nat\",\"v\":" ++ toString v ++ "}"
    | .lit (.strVal s) =>
        "{\"k\":\"str\",\"v\":" ++ _mStr s ++ "}"
    | .mdata _ inner =>
        _mExprJson inner depth
    | .proj structName idx s =>
        "{\"k\":\"proj\",\"s\":" ++ _mStr (toString structName) ++
        ",\"i\":" ++ toString idx ++
        ",\"e\":" ++ _mExprJson s (depth - 1) ++ "}"
    | .forallE n dom body bi =>
        "{\"k\":\"forall\",\"n\":" ++ _mStr (toString n) ++
        ",\"bi\":" ++ _mStr (_mBinderInfo bi) ++
        ",\"dom\":" ++ _mExprJson dom (depth - 1) ++
        ",\"body\":" ++ _mExprJson body (depth - 1) ++ "}"
    | .lam n dom body bi =>
        "{\"k\":\"lam\",\"n\":" ++ _mStr (toString n) ++
        ",\"bi\":" ++ _mStr (_mBinderInfo bi) ++
        ",\"dom\":" ++ _mExprJson dom (depth - 1) ++
        ",\"body\":" ++ _mExprJson body (depth - 1) ++ "}"
    | .letE n ty val body _ =>
        "{\"k\":\"let\",\"n\":" ++ _mStr (toString n) ++
        ",\"ty\":" ++ _mExprJson ty (depth - 1) ++
        ",\"val\":" ++ _mExprJson val (depth - 1) ++
        ",\"body\":" ++ _mExprJson body (depth - 1) ++ "}"
    | .app _ _ =>
        let fn := e.getAppFn
        let args := e.getAppArgs.toList
        "{\"k\":\"app\",\"fn\":" ++ _mExprJson fn (depth - 1) ++
        ",\"args\":" ++ _mList (args.map (fun a => _mExprJson a (depth - 1))) ++ "}"

-- Compact postorder serialization of the elaborated Expr DAG with bounded depth and node budgets.
-- Equality and hashing use Lean Expr identity/structure; all references point backward.
private partial def _mExprDagNode (e : Expr) (depth maxNodes : Nat) : StateM (Std.HashMap Expr Nat × Array String) Nat := do
  let (seen, nodes) ← get
  if let some id := seen[e]? then
    return id
  if nodes.size >= maxNodes then
    let id := nodes.size
    set (seen.insert e id, nodes.push "{\"k\":\"node_limit\"}")
    return id
  if depth == 0 then
    let id := nodes.size
    set (seen.insert e id, nodes.push "{\"k\":\"depth_limit\"}")
    return id
  let node ← match e with
    | .mdata _ inner => return ← _mExprDagNode inner depth maxNodes
    | .bvar idx => pure ("{\"k\":\"bvar\",\"i\":" ++ toString idx ++ "}")
    | .fvar id => pure ("{\"k\":\"fvar\",\"n\":" ++ _mStr (toString id.name) ++ "}")
    | .mvar id => pure ("{\"k\":\"mvar\",\"n\":" ++ _mStr (toString id.name) ++ "}")
    | .sort u => pure ("{\"k\":\"sort\",\"level\":" ++ _mLevelJson u ++ "}")
    | .const n levels => pure ("{\"k\":\"const\",\"n\":" ++ _mStr (toString n) ++ ",\"ls\":[" ++ String.intercalate "," (levels.map _mLevelJson) ++ "]}")
    | .lit (.natVal v) => pure ("{\"k\":\"nat\",\"v\":" ++ toString v ++ "}")
    | .lit (.strVal s) => pure ("{\"k\":\"str\",\"v\":" ++ _mStr s ++ "}")
    | .proj sn idx value => do
        let child ← _mExprDagNode value (depth - 1) maxNodes
        pure ("{\"k\":\"proj\",\"s\":" ++ _mStr (toString sn) ++ ",\"i\":" ++ toString idx ++ ",\"e\":" ++ toString child ++ "}")
    | .forallE n dom body bi | .lam n dom body bi => do
        let d ← _mExprDagNode dom (depth - 1) maxNodes
        let b ← _mExprDagNode body (depth - 1) maxNodes
        let k := if e.isForall then "forall" else "lam"
        pure ("{\"k\":" ++ _mStr k ++ ",\"n\":" ++ _mStr (toString n) ++ ",\"bi\":" ++ _mStr (_mBinderInfo bi) ++ ",\"dom\":" ++ toString d ++ ",\"body\":" ++ toString b ++ "}")
    | .letE n ty val body _ => do
        let t ← _mExprDagNode ty (depth - 1) maxNodes
        let v ← _mExprDagNode val (depth - 1) maxNodes
        let b ← _mExprDagNode body (depth - 1) maxNodes
        pure ("{\"k\":\"let\",\"n\":" ++ _mStr (toString n) ++ ",\"ty\":" ++ toString t ++ ",\"val\":" ++ toString v ++ ",\"body\":" ++ toString b ++ "}")
    | .app _ _ => do
        let fn ← _mExprDagNode e.getAppFn (depth - 1) maxNodes
        let args ← e.getAppArgs.toList.mapM (fun a => _mExprDagNode a (depth - 1) maxNodes)
        pure ("{\"k\":\"app\",\"fn\":" ++ toString fn ++ ",\"args\":[" ++ String.intercalate "," (args.map toString) ++ "]}")
  let (seen, nodes) ← get
  if nodes.size >= maxNodes then
    let id := nodes.size
    set (seen.insert e id, nodes.push "{\"k\":\"node_limit\"}")
    return id
  let id := nodes.size
  set (seen.insert e id, nodes.push node)
  return id

private def _mExprDagJson (e : Expr) (depth maxNodes : Nat) : String := Id.run do
  let (root, (_, nodes)) := (_mExprDagNode e depth maxNodes).run ({}, #[])
  return "{\"root\":" ++ toString root ++ ",\"nodes\":[" ++ String.intercalate "," nodes.toList ++ "]}"

private abbrev _mDepCache := Std.HashMap Name (List Name)

private def _mDirectDeps (env : Environment) (name : Name) : List Name :=
  match env.find? name with
  | none => []
  | some info =>
      let typeDeps := info.type.getUsedConstants.toList
      let valueDeps := match info with
        | .thmInfo v => v.value.getUsedConstants.toList
        | .defnInfo v => v.value.getUsedConstants.toList
        | _ => []
      typeDeps ++ valueDeps

private def _mTransitiveDeps (env : Environment) (roots : List Name)
    (initialCache : _mDepCache) (memoize : Bool) : _mDepCache × List Name × Nat × Nat := Id.run do
  let mut cache := initialCache
  let mut seen : Std.HashSet Name := {}
  let mut pending := roots
  let mut hits := 0
  let mut misses := 0
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if !seen.contains name then
      seen := seen.insert name
      let mut deps := []
      if let some cachedDeps := cache[name]? then
        hits := hits + 1
        deps := cachedDeps
      else
        misses := misses + 1
        deps := _mDirectDeps env name
        if memoize then cache := cache.insert name deps
      pending := deps ++ pending
  pure (cache, seen.toList, hits, misses)

private def _mExtractOne (declName : Name) (valDepth maxDagNodes : Nat) (includeTransitive dependencyOnly memoize proofDag : Bool)
    (cache : _mDepCache) : MetaM (String × _mDepCache) := do
  let env ← getEnv
  match env.find? declName with
  | none =>
      return ("{\"name\":" ++ _mStr (toString declName) ++ ",\"kind\":\"missing\"}", cache)
  | some cinfo =>
      let kindStr := match cinfo with
        | .thmInfo _    => "theorem"
        | .defnInfo _   => "defn"
        | .axiomInfo _  => "axiom"
        | .opaqueInfo _ => "opaque"
        | .inductInfo _ => "induct"
        | .ctorInfo _   => "ctor"
        | .quotInfo _   => "quot"
        | .recInfo _    => "rec"
      let ty := cinfo.type
      let tyFmt ← if dependencyOnly then pure "" else (toString <$> ppExpr ty)
      -- Preserve deeply nested elaborated evidence while retaining a finite
      -- guard against pathological trees. Depth 32 truncated ordinary types.
      let tyJson := if dependencyOnly then "null" else _mExprJson ty 128
      let tyDeps := (ty.getUsedConstants.toList.map (fun n => _mStr (toString n)))
      let valOpt : Option Expr := match cinfo with
        | .thmInfo v  => some v.value
        | .defnInfo v => some v.value
        | _           => none
      let valDepNames : List Name := match valOpt with
        | some v => v.getUsedConstants.toList
        | none => []
      let (hasVal, valJson, valDeps) := match valOpt with
        | some v =>
          (true, (if dependencyOnly then "null" else if proofDag then _mExprDagJson v valDepth maxDagNodes else _mExprJson v valDepth), valDepNames.map (fun n => _mStr (toString n)))
        | none =>
            (false, "null", [])
      let (cache, transitiveNames, cacheHits, cacheMisses) := if includeTransitive then
          _mTransitiveDeps env valDepNames cache memoize
        else (cache, [], 0, 0)
      let transitiveDeps := transitiveNames.map (fun n => _mStr (toString n))
      let valFmt ← if dependencyOnly || proofDag then pure "" else match valOpt with
        | some v => (toString <$> ppExpr v)
        | none => pure ""
      -- Normalize only a closed, checked Fin constructor proof argument.
      -- Keep the original expression and audit dependencies unchanged.
      let normalizedJson ← if dependencyOnly || proofDag then pure "null" else
        match valOpt with
        | none => pure "null"
        | some original =>
          try
            let candidate := original.replace fun e =>
              let args := e.getAppArgs
              if e.getAppFn.isConstOf ``Fin.mk && args.size == 3 then
                let bound := args[0]!
                let proof := args[2]!
                let bargs := bound.getAppArgs
                if bound.getAppFn.isConstOf ``Nat.succ && bargs.size == 1 &&
                    !proof.getAppFn.isConstOf ``Nat.succ_pos then
                  some (mkAppN e.getAppFn #[bound, args[1]!, mkApp (mkConst ``Nat.succ_pos) bargs[0]!])
                else none
              else none
            if candidate == original then pure "null" else
              check candidate
              let candidateTy ← inferType candidate
              if (← isDefEq candidateTy ty) && (← isDefEq original candidate) then
                pure (_mExprJson candidate valDepth)
              else pure "null"
          catch _ => pure "null"
      let axArr ← Lean.collectAxioms declName
      let axList := axArr.toList.map (fun n => _mStr (toString n))
      return ("{" ++
        "\"name\":" ++ _mStr (toString declName) ++ "," ++
        "\"kind\":" ++ _mStr kindStr ++ "," ++
        "\"type_pp\":" ++ _mStr (toString tyFmt) ++ "," ++
        "\"type_expr\":" ++ tyJson ++ "," ++
        "\"has_value\":" ++ (if hasVal then "true" else "false") ++ "," ++
        "\"value_expr\":" ++ (if proofDag then "null" else valJson) ++ "," ++
        "\"normalized_value_expr\":" ++ normalizedJson ++ "," ++
        "\"value_expr_dag\":" ++ (if proofDag then valJson else "null") ++ "," ++
        "\"proof_expr_hash\":" ++ (match valOpt with | some v => _mStr (toString (hash v)) | none => "null") ++ "," ++
        "\"value_pp\":" ++ _mStr (toString valFmt) ++ "," ++
        "\"dependency_only\":" ++ (if dependencyOnly then "true" else "false") ++ "," ++
        "\"transitive_cache_hits\":" ++ toString cacheHits ++ "," ++
        "\"transitive_cache_misses\":" ++ toString cacheMisses ++ "," ++
        "\"type_deps\":" ++ _mList tyDeps ++ "," ++
        "\"proof_deps\":" ++ _mList valDeps ++ "," ++
        "\"transitive_proof_deps\":" ++ _mList transitiveDeps ++ "," ++
        "\"axioms\":" ++ _mList axList ++
      "}", cache)

private def _mRigidLevels (count : Nat) : List Level :=
  (List.range count).map fun i => .param (.num `morphCompareUniverse i)

private def _mCompareDeclarationTypes (leftName rightName : Name) : MetaM String := do
  let env ← getEnv
  match env.find? leftName, env.find? rightName with
  | some leftInfo, some rightInfo =>
      let leftParams := leftInfo.levelParams
      let rightParams := rightInfo.levelParams
      let levels := _mRigidLevels (max leftParams.length rightParams.length)
      let leftType := leftInfo.type.instantiateLevelParams leftParams (levels.take leftParams.length)
      let rightType := rightInfo.type.instantiateLevelParams rightParams (levels.take rightParams.length)
      let syntaxEqual := leftType == rightType
      let definitionallyEqual ← if leftParams.length == rightParams.length then
        isDefEq leftType rightType else pure false
      let leftFmt ← ppExpr leftType
      let rightFmt ← ppExpr rightType
      return "{\"left\":" ++ _mStr (toString leftName) ++
        ",\"right\":" ++ _mStr (toString rightName) ++
        ",\"left_universes\":" ++ toString leftParams.length ++
        ",\"right_universes\":" ++ toString rightParams.length ++
        ",\"syntax_equal\":" ++ (if syntaxEqual then "true" else "false") ++
        ",\"definitional_equal\":" ++ (if definitionallyEqual then "true" else "false") ++
        ",\"left_type\":" ++ _mStr (toString leftFmt) ++
        ",\"right_type\":" ++ _mStr (toString rightFmt) ++ "}"
  | _, _ =>
      return "{\"left\":" ++ _mStr (toString leftName) ++
        ",\"right\":" ++ _mStr (toString rightName) ++
        ",\"error\":\"declaration missing\"}"

private def _mCompareDeclarationTypeToValue (leftName rightName : Name) : MetaM String := do
  let env ← getEnv
  match env.find? leftName, env.find? rightName with
  | some leftInfo, some (.defnInfo rightInfo) =>
      let leftParams := leftInfo.levelParams
      let rightParams := rightInfo.levelParams
      let levels := _mRigidLevels (max leftParams.length rightParams.length)
      let leftType := leftInfo.type.instantiateLevelParams leftParams (levels.take leftParams.length)
      let rightValue := rightInfo.value.instantiateLevelParams rightParams (levels.take rightParams.length)
      let syntaxEqual := leftType == rightValue
      let definitionallyEqual ← if leftParams.length == rightParams.length then
        isDefEq leftType rightValue else pure false
      let leftFmt ← ppExpr leftType
      let rightFmt ← ppExpr rightValue
      return "{\"left\":" ++ _mStr (toString leftName) ++
        ",\"right\":" ++ _mStr (toString rightName) ++
        ",\"left_universes\":" ++ toString leftParams.length ++
        ",\"right_universes\":" ++ toString rightParams.length ++
        ",\"syntax_equal\":" ++ (if syntaxEqual then "true" else "false") ++
        ",\"definitional_equal\":" ++ (if definitionallyEqual then "true" else "false") ++
        ",\"left_type\":" ++ _mStr (toString leftFmt) ++
        ",\"right_type\":" ++ _mStr (toString rightFmt) ++ "}"
  | _, _ =>
      return "{\"left\":" ++ _mStr (toString leftName) ++
        ",\"right\":" ++ _mStr (toString rightName) ++
        ",\"error\":\"source declaration or statement definition missing\"}"

end MorphReverseExtractor
'''


def _find_elan_bin() -> str:
    for cand in ("lake", os.path.expanduser("~/.elan/bin/lake")):
        if cand == "lake":
            continue
        if Path(cand).exists():
            return cand
    return "lake"


def _digest_obj(obj: Any) -> str:
    payload = json.dumps(obj, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()[:24]


def _extract_source_snippet(source_text: str | None, decl_name: str) -> str | None:
    if not source_text:
        return None
    short = decl_name.split(".")[-1]
    pattern = re.compile(
        rf"^((?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?(?:theorem|lemma|def)\s+{re.escape(short)}\b.*?)(?=\n(?:@\[|theorem|lemma|def|section|end|namespace|#|\Z))",
        flags=re.MULTILINE | re.DOTALL,
    )
    m = pattern.search(source_text)
    return m.group(1).strip() if m else None


def discover_declarations_in_lean_source(source_text: str) -> list[str]:
    """Find top-level `theorem`/`lemma` names declared in a `.lean` source file (respecting `namespace`)."""
    names: list[str] = []
    ns_stack: list[str] = []
    for line in source_text.splitlines():
        s = line.strip()
        m_ns = re.match(r"^namespace\s+([A-Za-z_][A-Za-z0-9_.]*)", s)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = re.match(r"^end(?:\s+([A-Za-z_][A-Za-z0-9_.]*))?$", s)
        if m_end and ns_stack:
            ns_stack.pop()
            continue
        m_decl = re.match(r"^(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)", s)
        if m_decl:
            base = m_decl.group(1)
            full = ".".join(ns_stack + [base]) if ns_stack else base
            names.append(full)
    return names


class AmbiguousDeclarationError(RuntimeError):
    """Raised when an unqualified theorem name matches multiple declarations in a source file."""


def resolve_theorem_names(requested: list[str], available: list[str]) -> list[str]:
    """Resolve user-supplied theorem names against declarations found in a Lean source file.

    Fully qualified names (containing `.`) pass through unchanged so extraction reports
    a clean "not found" if genuinely absent. Unqualified names are matched against the
    base names of `available`; a base name matching several fully qualified declarations
    is rejected as ambiguous rather than silently guessing one.
    """
    available_set = set(available)
    resolved: list[str] = []
    for name in requested:
        if name in available_set:
            resolved.append(name)
            continue
        if "." in name:
            resolved.append(name)
            continue
        matches = sorted(d for d in available_set if d.rsplit(".", 1)[-1] == name)
        if len(matches) == 1:
            resolved.append(matches[0])
        elif len(matches) > 1:
            raise AmbiguousDeclarationError(
                f"Ambiguous theorem name `{name}` matches {len(matches)} declarations: "
                + ", ".join(matches)
            )
        else:
            resolved.append(name)
    return resolved


MAX_ALLOWED_VALUE_DEPTH = 1024
DEFAULT_MAX_DAG_NODES = 50_000
MAX_ALLOWED_DAG_NODES = 200_000


def extract_declarations(
    decl_names: list[str],
    repo_root: Path,
    *,
    profile: str = "lean-core",
    imports: list[str] | None = None,
    lean_source: str | None = None,
    source_file: str | None = None,
    value_depth: int = 16,
    max_dag_nodes: int = DEFAULT_MAX_DAG_NODES,
    include_transitive_deps: bool = False,
    dependency_only: bool = False,
    proof_dag: bool = False,
    memoize_transitive_deps: bool = True,
    compare_type_pairs: list[tuple[str, str]] | None = None,
    compare_type_value_pairs: list[tuple[str, str]] | None = None,
    timeout: int = 60,
) -> list[ExtractedDeclaration]:
    """Extract elaborated `Lean.Expr`, dependencies, and kernel axioms for one or more declarations.

    Runs Lean 4's actual elaborator and `Lean.Environment` via `lake env lean --stdin`.
    Zero LLM involvement; zero regex-only statement parsing.
    Enforces explicit bounded depth/node/time budgets and fails closed on budget exhaustion.
    """
    # Dependency-only extraction does not serialize a value tree. Zero is
    # therefore a valid sentinel in this mode, not an unlimited depth budget.
    minimum_depth = 0 if dependency_only else 1
    if not (minimum_depth <= int(value_depth) <= MAX_ALLOWED_VALUE_DEPTH):
        raise ValueError(f"value_depth must be within [{minimum_depth}, {MAX_ALLOWED_VALUE_DEPTH}]")
    if not (1 <= int(max_dag_nodes) <= MAX_ALLOWED_DAG_NODES):
        raise ValueError(f"max_dag_nodes must be within [1, {MAX_ALLOWED_DAG_NODES}]")
    env_info = resolve_environment(repo_root, profile=profile)
    if dependency_only and not include_transitive_deps:
        raise ValueError("dependency_only extraction requires include_transitive_deps=True")
    imp_list = list(imports or [])
    if "Lean" not in imp_list:
        imp_list.insert(0, "Lean")

    # Build Lean driver script: imports first, then optional Lean source, then extractor + #eval
    header_lines: list[str] = []
    body_lines: list[str] = []

    if lean_source is not None:
        # Move any `import ...` lines in `lean_source` to the top so Lean accepts `import Lean` cleanly
        seen_imports: set[str] = set()
        for imp in imp_list:
            if imp not in seen_imports:
                header_lines.append(f"import {imp}")
                seen_imports.add(imp)
        for line in lean_source.splitlines():
            m = re.match(r"^\s*import\s+([A-Za-z0-9_.]+)", line)
            if m:
                mod = m.group(1)
                if mod not in seen_imports:
                    header_lines.append(f"import {mod}")
                    seen_imports.add(mod)
            else:
                # Strip `#print` / `#check` commands from user source so stdout stays clean JSON
                if re.match(r"^\s*#(?:print|check|eval)\b", line):
                    continue
                body_lines.append(line)
    else:
        for imp in imp_list:
            header_lines.append(f"import {imp}")

    # Close any open namespaces in user source cleanly by putting extractor inside a dedicated run_meta block
    # Wait: if user source leaves a namespace open, prefix `Lean.` / `_root_.` — simpler: append eval commands
    name_exprs = ", ".join(f"`{n}" for n in decl_names)
    compare_pairs = compare_type_pairs or []
    for left, right in compare_pairs:
        if (
            "." not in left
            or "." not in right
            or not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9'.]*", left)
            or not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9'.]*", right)
        ):
            raise ValueError("comparison names must be qualified Lean identifiers")
    compare_exprs = ", ".join(f"(`{left}, `{right})" for left, right in compare_pairs)
    compare_value_pairs = compare_type_value_pairs or []
    for left, right in compare_value_pairs:
        if (
            "." not in left
            or "." not in right
            or not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9'.]*", left)
            or not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9'.]*", right)
        ):
            raise ValueError("type-to-value comparison names must be qualified Lean identifiers")
    compare_value_exprs = ", ".join(f"(`{left}, `{right})" for left, right in compare_value_pairs)
    eval_block = f"""
{_LEAN_EXTRACTOR_META}

elab "#morph_extract" : command => Lean.Elab.Command.liftTermElabM do
  let names : List Lean.Name := [{name_exprs}]
  let mut depCache : _mDepCache := {{}}
  let mut parts : List String := []
  for n in names do
    let (s, nextCache) ← _mExtractOne n {value_depth} {max_dag_nodes} {str(include_transitive_deps).lower()} {str(dependency_only).lower()} {str(memoize_transitive_deps).lower()} {str(proof_dag).lower()} depCache
    depCache := nextCache
    parts := parts ++ [s]
  IO.println ("MORPH_EXTRACT_BEGIN" ++ "[" ++ String.intercalate "," parts ++ "]" ++ "MORPH_EXTRACT_END")
  let comparePairs : List (Lean.Name × Lean.Name) := [{compare_exprs}]
  let mut comparisons : List String := []
  for (left, right) in comparePairs do
    comparisons := comparisons ++ [← _mCompareDeclarationTypes left right]
  let compareValuePairs : List (Lean.Name × Lean.Name) := [{compare_value_exprs}]
  for (left, right) in compareValuePairs do
    comparisons := comparisons ++ [← _mCompareDeclarationTypeToValue left right]
  IO.println ("MORPH_COMPARE_BEGIN" ++ "[" ++ String.intercalate "," comparisons ++ "]" ++ "MORPH_COMPARE_END")

#morph_extract
"""
    full_script = "\n".join(header_lines) + "\n\n" + "\n".join(body_lines) + "\n" + eval_block

    lake_bin = _find_elan_bin()
    try:
        proc = subprocess.run(
            [lake_bin, "env", "lean", "--stdin"],
            cwd=str(env_info.workspace_dir),
            input=full_script,
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return [
            ExtractedDeclaration(
                name=n,
                kind="missing",
                type_expr=None,
                type_pp="",
                has_value=False,
                value_expr=None,
                profile=profile,
                toolchain=env_info.lean_toolchain,
                module_imports=imp_list,
                source_file=source_file,
                error=f"Lean extraction timed out after {timeout}s",
            )
            for n in decl_names
        ]

    combined = proc.stdout + "\n" + proc.stderr
    m_json = re.search(r"MORPH_EXTRACT_BEGIN(.*?)MORPH_EXTRACT_END", combined, flags=re.DOTALL)
    source_diagnostics = proc.stderr.strip()
    if not source_diagnostics and "MORPH_EXTRACT_BEGIN" in proc.stdout:
        source_diagnostics = proc.stdout.split("MORPH_EXTRACT_BEGIN", 1)[0].strip()
    if not m_json:
        err_msg = combined.strip()[-4000:] or f"Lean exited with code {proc.returncode} without extraction output."
        return [
            ExtractedDeclaration(
                name=n,
                kind="missing",
                type_expr=None,
                type_pp="",
                has_value=False,
                value_expr=None,
                profile=profile,
                toolchain=env_info.lean_toolchain,
                module_imports=imp_list,
                source_file=source_file,
                error=err_msg,
            )
            for n in decl_names
        ]

    try:
        raw_items = json.loads(m_json.group(1))
    except json.JSONDecodeError as exc:
        return [
            ExtractedDeclaration(
                name=n,
                kind="missing",
                type_expr=None,
                type_pp="",
                has_value=False,
                value_expr=None,
                profile=profile,
                toolchain=env_info.lean_toolchain,
                module_imports=imp_list,
                source_file=source_file,
                error=f"JSON decode error in Lean extractor output: {exc}",
            )
            for n in decl_names
        ]

    comparisons_match = re.search(
        r"MORPH_COMPARE_BEGIN(.*?)MORPH_COMPARE_END", combined, flags=re.DOTALL
    )
    comparisons: dict[str, dict[str, Any]] = {}
    if comparisons_match is not None:
        try:
            comparison_items = json.loads(comparisons_match.group(1))
            comparisons = {
                f"{item.get('left', '')}|{item.get('right', '')}": item
                for item in comparison_items
            }
        except (json.JSONDecodeError, AttributeError, TypeError):
            comparisons = {}

    results: list[ExtractedDeclaration] = []
    for item in raw_items:
        dname = item.get("name", "")
        kind = item.get("kind", "missing")
        if kind == "missing":
            missing_error = f"Declaration `{dname}` not found in Lean environment ({profile})."
            if proc.returncode != 0:
                diagnostic = source_diagnostics[-4000:] or proc.stdout.strip()[-1000:]
                missing_error = (
                    f"Lean exited with code {proc.returncode}; declaration `{dname}` was not found."
                    + (f" Diagnostics: {diagnostic}" if diagnostic else "")
                )
            results.append(
                ExtractedDeclaration(
                    name=dname,
                    kind="missing",
                    type_expr=None,
                    type_pp="",
                    has_value=False,
                    value_expr=None,
                    profile=profile,
                    toolchain=env_info.lean_toolchain,
                    module_imports=imp_list,
                    source_file=source_file,
                    error=missing_error,
                )
            )
            continue

        axioms = list(item.get("axioms", []))
        clean_ax = not any(a in FORBIDDEN_AXIOMS or a not in STANDARD_LEAN_AXIOMS for a in axioms)
        is_classical = "Classical.choice" in axioms
        ty_expr = item.get("type_expr")
        val_expr = item.get("value_expr")
        ty_deps = sorted(set(item.get("type_deps", [])))
        pf_deps = sorted(set(item.get("proof_deps", [])))
        transitive_pf_deps = sorted(set(item.get("transitive_proof_deps", [])))

        results.append(
            ExtractedDeclaration(
                name=dname,
                kind=kind,
                type_expr=ty_expr,
                type_pp=item.get("type_pp", ""),
                has_value=bool(item.get("has_value", False)),
                value_expr=val_expr,
                normalized_value_expr=item.get("normalized_value_expr") if clean_ax and proc.returncode == 0 else None,
                value_expr_dag=item.get("value_expr_dag"),
                proof_expr_hash=str(item.get("proof_expr_hash") or ""),
                value_pp=item.get("value_pp") or None,
                type_deps=ty_deps,
                proof_deps=pf_deps,
                transitive_proof_deps=transitive_pf_deps,
                axioms=axioms,
                clean_axioms=clean_ax,
                is_classical=is_classical,
                profile=profile,
                toolchain=env_info.lean_toolchain,
                module_imports=imp_list,
                source_file=source_file,
                source_snippet=_extract_source_snippet(lean_source, dname),
                statement_digest="" if bool(item.get("dependency_only", False)) else _digest_obj(ty_expr),
                proof_digest=(
                    ""
                    if bool(item.get("dependency_only", False))
                    else (_digest_obj(item.get("value_expr_dag")) if item.get("value_expr_dag") is not None else _digest_obj(val_expr) if val_expr is not None else "")
                ),
                dependency_digest=_digest_obj({"type_deps": ty_deps, "proof_deps": pf_deps, "axioms": axioms}),
                type_comparisons=comparisons,
                dependency_only=bool(item.get("dependency_only", False)),
                transitive_cache_hits=int(item.get("transitive_cache_hits", 0)),
                transitive_cache_misses=int(item.get("transitive_cache_misses", 0)),
                error=None if proc.returncode == 0 else (
                    f"Lean reported errors (rc={proc.returncode}): "
                    + (source_diagnostics[-4000:] or proc.stdout.strip()[-1000:])
                ),
            )
        )
    return results
