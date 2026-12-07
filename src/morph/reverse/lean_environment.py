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
    type_deps: list[str] = field(default_factory=list)
    proof_deps: list[str] = field(default_factory=list)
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
    error: str | None = None

    @property
    def ok(self) -> bool:
        return self.error is None and self.kind != "missing" and self.type_expr is not None

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "kind": self.kind,
            "type_pp": self.type_pp,
            "type_expr": self.type_expr,
            "has_value": self.has_value,
            "value_expr": self.value_expr,
            "type_deps": list(self.type_deps),
            "proof_deps": list(self.proof_deps),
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
            "error": self.error,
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
    | .sort _ =>
        "{\"k\":\"sort\"}"
    | .const n _ =>
        "{\"k\":\"const\",\"n\":" ++ _mStr (toString n) ++ "}"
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

private def _mExtractOne (declName : Name) (valDepth : Nat) : MetaM String := do
  let env ← getEnv
  match env.find? declName with
  | none =>
      return "{\"name\":" ++ _mStr (toString declName) ++ ",\"kind\":\"missing\"}"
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
      let tyFmt ← ppExpr ty
      let tyJson := _mExprJson ty 32
      let tyDeps := (ty.getUsedConstants.toList.map (fun n => _mStr (toString n)))
      let valOpt : Option Expr := match cinfo with
        | .thmInfo v  => some v.value
        | .defnInfo v => some v.value
        | _           => none
      let (hasVal, valJson, valDeps) := match valOpt with
        | some v =>
            (true, _mExprJson v valDepth, v.getUsedConstants.toList.map (fun n => _mStr (toString n)))
        | none =>
            (false, "null", [])
      let axArr ← Lean.collectAxioms declName
      let axList := axArr.toList.map (fun n => _mStr (toString n))
      return "{" ++
        "\"name\":" ++ _mStr (toString declName) ++ "," ++
        "\"kind\":" ++ _mStr kindStr ++ "," ++
        "\"type_pp\":" ++ _mStr (toString tyFmt) ++ "," ++
        "\"type_expr\":" ++ tyJson ++ "," ++
        "\"has_value\":" ++ (if hasVal then "true" else "false") ++ "," ++
        "\"value_expr\":" ++ valJson ++ "," ++
        "\"type_deps\":" ++ _mList tyDeps ++ "," ++
        "\"proof_deps\":" ++ _mList valDeps ++ "," ++
        "\"axioms\":" ++ _mList axList ++
      "}"

end MorphReverseExtractor
'''


def _find_elan_bin() -> str:
    for cand in ("lake", "/Users/ada/.elan/bin/lake", os.path.expanduser("~/.elan/bin/lake")):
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


def extract_declarations(
    decl_names: list[str],
    repo_root: Path,
    *,
    profile: str = "lean-core",
    imports: list[str] | None = None,
    lean_source: str | None = None,
    source_file: str | None = None,
    value_depth: int = 16,
    timeout: int = 60,
) -> list[ExtractedDeclaration]:
    """Extract elaborated `Lean.Expr`, dependencies, and kernel axioms for one or more declarations.

    Runs Lean 4's actual elaborator and `Lean.Environment` via `lake env lean --stdin`.
    Zero LLM involvement; zero regex-only statement parsing.
    """
    env_info = resolve_environment(repo_root, profile=profile)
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
    eval_block = f"""
{_LEAN_EXTRACTOR_META}

elab "#morph_extract" : command => Lean.Elab.Command.liftTermElabM do
  let names : List Lean.Name := [{name_exprs}]
  let mut parts : List String := []
  for n in names do
    let s ← _mExtractOne n {value_depth}
    parts := parts ++ [s]
  IO.println ("MORPH_EXTRACT_BEGIN" ++ "[" ++ String.intercalate "," parts ++ "]" ++ "MORPH_EXTRACT_END")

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
    if not m_json:
        err_msg = combined.strip()[:600] or f"Lean exited with code {proc.returncode} without extraction output."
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

    results: list[ExtractedDeclaration] = []
    for item in raw_items:
        dname = item.get("name", "")
        kind = item.get("kind", "missing")
        if kind == "missing":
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
                    error=f"Declaration `{dname}` not found in Lean environment ({profile}).",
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

        results.append(
            ExtractedDeclaration(
                name=dname,
                kind=kind,
                type_expr=ty_expr,
                type_pp=item.get("type_pp", ""),
                has_value=bool(item.get("has_value", False)),
                value_expr=val_expr,
                type_deps=ty_deps,
                proof_deps=pf_deps,
                axioms=axioms,
                clean_axioms=clean_ax,
                is_classical=is_classical,
                profile=profile,
                toolchain=env_info.lean_toolchain,
                module_imports=imp_list,
                source_file=source_file,
                source_snippet=_extract_source_snippet(lean_source, dname),
                statement_digest=_digest_obj(ty_expr),
                proof_digest=_digest_obj(val_expr) if val_expr is not None else "",
                dependency_digest=_digest_obj({"type_deps": ty_deps, "proof_deps": pf_deps, "axioms": axioms}),
                error=None if proc.returncode == 0 else f"Lean reported errors (rc={proc.returncode}): {proc.stderr[:300]}",
            )
        )
    return results
