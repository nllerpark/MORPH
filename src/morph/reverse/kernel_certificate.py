"""Fail-closed Lean kernel replay for typed reverse statements.

The bridge accepts only a fresh complete extraction from a pinned workspace,
emits the decoded statement through MORPH's normal Lean emitter, and asks Lean
to check an exact proof-term reconstruction against that emitted statement.
Receipts are process-local audit records; serialized receipt dictionaries are
never accepted as verification evidence.
"""

from __future__ import annotations

import hashlib
import json
import re
import textwrap
import time
from dataclasses import dataclass, field, fields, is_dataclass
from pathlib import Path
from typing import Any

from ..ast_nodes import Binder, LeanExprSyntaxNode, Quantifier, TypedMapApplicationExpr
from ..backend.lean_emitter import emit_lean
from ..env_config import PROFILE_MATHLIB
from ..ir import ProofIR, TypedAssumption, TypedBinder
from ..passes.theorem_registry import TheoremRegistry
from ..types import SpaceType, UniverseType
from .expression_decoder import (
    DecodedStatement,
    LeanExprDecoder,
    _universe_level_expr,
    decode_lean_declaration,
    decode_structured_lean_statement,
)
from .lean_environment import ExtractedDeclaration, extract_declarations, resolve_environment

_CERTIFICATE_SEAL = object()
_ISSUED_RECEIPTS: dict[int, tuple[object, str]] = {}
_REIFIER_DEPENDENCIES = frozenset({"Function.const", "instOfNatNat"})
_TRANSITIVE_CACHE_SEAL = object()
_TRANSITIVE_DEPENDENCY_CACHE: dict[str, tuple[object, dict[str, Any], str]] = {}


def _sha(value: Any) -> str:
    data = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(data).hexdigest()


def _environment_digest(workspace: Path, source_file: Path, profile: str, imports: list[str]) -> str:
    env = resolve_environment(workspace, profile=profile)
    manifest = workspace / "lake-manifest.json"
    lakefile = workspace / "lakefile.lean"
    toolchain = workspace / "lean-toolchain"
    identity = {
        "profile": env.profile,
        "workspace": str(env.workspace_dir.resolve()),
        "toolchain": env.lean_toolchain,
        "mathlib_dir": str(env.mathlib_dir.resolve()) if env.mathlib_dir else None,
        "mathlib_commit": env.mathlib_commit,
        "source_path": str(source_file.resolve()),
        "source_sha256": hashlib.sha256(source_file.read_bytes()).hexdigest(),
        "lake_manifest_sha256": hashlib.sha256(manifest.read_bytes()).hexdigest() if manifest.is_file() else None,
        "lakefile_sha256": hashlib.sha256(lakefile.read_bytes()).hexdigest() if lakefile.is_file() else None,
        "toolchain_file_sha256": hashlib.sha256(toolchain.read_bytes()).hexdigest() if toolchain.is_file() else None,
        "imports": sorted(imports),
    }
    return _sha(identity)


def _transitive_cache_key(environment_digest: str, declaration: ExtractedDeclaration) -> str:
    return _sha({
        "environment": environment_digest,
        "name": declaration.name,
        "statement_digest": declaration.statement_digest,
        "proof_digest": declaration.proof_digest,
        "dependency_digest": declaration.dependency_digest,
        "type_deps": sorted(declaration.type_deps),
        "proof_deps": sorted(declaration.proof_deps),
        "axioms": sorted(declaration.axioms),
    })


def _read_transitive_cache(key: str, declaration: ExtractedDeclaration) -> list[str] | None:
    entry = _TRANSITIVE_DEPENDENCY_CACHE.get(key)
    if entry is None:
        return None
    seal, payload, integrity = entry
    if seal is not _TRANSITIVE_CACHE_SEAL or payload.get("key") != key or integrity != _sha(payload):
        _TRANSITIVE_DEPENDENCY_CACHE.pop(key, None)
        return None
    closure = payload.get("closure")
    if not isinstance(closure, list) or any(not isinstance(dep, str) for dep in closure):
        _TRANSITIVE_DEPENDENCY_CACHE.pop(key, None)
        return None
    result = sorted(set(closure))
    if not set(declaration.proof_deps) <= set(result):
        _TRANSITIVE_DEPENDENCY_CACHE.pop(key, None)
        return None
    return result


def _write_transitive_cache(key: str, closure: list[str]) -> None:
    payload = {"key": key, "closure": sorted(set(closure))}
    _TRANSITIVE_DEPENDENCY_CACHE[key] = (_TRANSITIVE_CACHE_SEAL, payload, _sha(payload))


def _decl_key(name: str) -> str:
    slug = re.sub(r"[^A-Za-z_0-9]+", "_", name).strip("_")
    return f"{slug}_{hashlib.sha256(name.encode()).hexdigest()[:10]}"


def _replay_name(name: str) -> str:
    return f"MorphCertificate.replay_{_decl_key(name)}"


def _emitted_name(name: str) -> str:
    return f"MorphGenerated.morph_reconstructed_{_decl_key(name)}"


@dataclass(frozen=True)
class KernelCertificateReceipt:
    declaration: str
    source_statement_digest: str
    emitted_statement_hash: str
    source_proof_digest: str
    source_dependency_digest: str
    replayed_dependencies: tuple[str, ...]
    emitted_dependencies: tuple[str, ...]
    axioms: tuple[str, ...]
    toolchain: str
    source_file_sha256: str
    generated_file_sha256: str
    lean_exit_code: int
    _seal: object = field(repr=False, compare=False)
    _integrity: str = field(repr=False, compare=False)
    source_dependencies: tuple[str, ...] = ()
    source_transitive_dependencies: tuple[str, ...] = ()
    replayed_transitive_dependencies: tuple[str, ...] = ()
    dependency_differences: tuple[str, ...] = ()
    statement_syntax_equal: bool = False
    statement_definitional_equal: bool = False
    source_universe_arity: int = 0
    replay_universe_arity: int = 0
    source_emitted_statement_syntax_equal: bool = False
    source_emitted_statement_definitional_equal: bool = False
    emitted_universe_arity: int = 0

    def _payload(self) -> dict[str, Any]:
        return {
            "declaration": self.declaration,
            "source_statement_digest": self.source_statement_digest,
            "emitted_statement_hash": self.emitted_statement_hash,
            "source_proof_digest": self.source_proof_digest,
            "source_dependency_digest": self.source_dependency_digest,
            "replayed_dependencies": self.replayed_dependencies,
            "emitted_dependencies": self.emitted_dependencies,
            "axioms": self.axioms,
            "toolchain": self.toolchain,
            "source_file_sha256": self.source_file_sha256,
            "generated_file_sha256": self.generated_file_sha256,
            "lean_exit_code": self.lean_exit_code,
            "source_dependencies": self.source_dependencies,
            "source_transitive_dependencies": self.source_transitive_dependencies,
            "replayed_transitive_dependencies": self.replayed_transitive_dependencies,
            "dependency_differences": self.dependency_differences,
            "statement_syntax_equal": self.statement_syntax_equal,
            "statement_definitional_equal": self.statement_definitional_equal,
            "source_universe_arity": self.source_universe_arity,
            "replay_universe_arity": self.replay_universe_arity,
            "source_emitted_statement_syntax_equal": self.source_emitted_statement_syntax_equal,
            "source_emitted_statement_definitional_equal": self.source_emitted_statement_definitional_equal,
            "emitted_universe_arity": self.emitted_universe_arity,
        }

    def to_dict(self) -> dict[str, Any]:
        return {**self._payload(), "kernel_checked": validate_kernel_receipt(self)}


@dataclass(frozen=True)
class KernelCertificateResult:
    succeeded: bool
    receipts: tuple[KernelCertificateReceipt, ...] = ()
    generated_lean: str = ""
    errors: tuple[str, ...] = ()
    dependency_cache_hits: int = 0
    dependency_cache_misses: int = 0
    transitive_extraction_seconds: float = 0.0


def validate_kernel_receipt(receipt: object) -> bool:
    if not isinstance(receipt, KernelCertificateReceipt):
        return False
    if receipt._seal is not _CERTIFICATE_SEAL or receipt.lean_exit_code != 0:
        return False
    issued = _ISSUED_RECEIPTS.get(id(receipt))
    return (
        issued is not None
        and issued[0] is receipt
        and issued[1] == receipt._integrity
        and receipt._integrity == _sha(receipt._payload())
    )


def _issue_receipt(payload: dict[str, Any]) -> KernelCertificateReceipt:
    integrity = _sha(payload)
    receipt = KernelCertificateReceipt(
        **payload,
        _seal=_CERTIFICATE_SEAL,
        _integrity=integrity,
    )
    _ISSUED_RECEIPTS[id(receipt)] = (receipt, integrity)
    return receipt


def _inside(path: Path, root: Path) -> bool:
    try:
        path.resolve().relative_to(root.resolve())
        return True
    except ValueError:
        return False


def _module_import_for_source(source_file: Path, workspace: Path) -> str | None:
    source_hash = hashlib.sha256(source_file.read_bytes()).hexdigest()
    matches: list[str] = []
    src_root = workspace / "src"
    if not src_root.is_dir():
        return None
    for candidate in src_root.rglob(source_file.name):
        if hashlib.sha256(candidate.read_bytes()).hexdigest() != source_hash:
            continue
        matches.append(".".join(candidate.relative_to(src_root).with_suffix("").parts))
    return matches[0] if len(matches) == 1 else None


def _make_ir(decoded: DecodedStatement, theorem_name: str) -> ProofIR:
    type_binders = [
        TypedBinder(name, UniverseType(sort), binder_info=decoded.telescope_binder_info.get(name, "implicit"))
        for name, sort in decoded.type_params
    ]
    binders = type_binders + [TypedBinder(b.name, b.ty, binder_info=b.binder_info) for b in decoded.binders]
    assumptions = [TypedAssumption(a.name, a.prop, binder_info=a.binder_info) for a in decoded.assumptions]
    assert decoded.conclusion is not None
    return ProofIR(
        theorem_name=theorem_name,
        binders=binders,
        assumptions=assumptions,
        conclusion=decoded.conclusion,
        typeclass_constraints=list(decoded.typeclass_constraints),
        frontend="lean-kernel-reconstruction",
        telescope_order=list(decoded.telescope_arguments),
    )


def _replay_declaration(name: str, type_expr: str, proof_term: str) -> str:
    term = textwrap.indent(proof_term.strip(), "    ")
    return (
        f"theorem {name} : ({type_expr}) := by\n"
        f"  exact\n{term}\n"
    )


def _render_kernel_expr(node: dict[str, Any], ctx: list[str], fresh: list[int]) -> str:
    kind = node.get("k")
    if kind == "bvar":
        index = int(node.get("i", -1))
        if index < 0 or index >= len(ctx):
            raise ValueError("proof expression contains an unresolved de Bruijn variable")
        return ctx[index]
    if kind == "const":
        name = str(node.get("n", ""))
        if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9'.]*", name):
            raise ValueError("proof expression contains an unsafe constant name")
        levels = node.get("ls", [])
        if not isinstance(levels, list):
            raise ValueError("proof expression contains malformed universe levels")
        rendered_levels = [_universe_level_expr(level) for level in levels]
        if any(level is None for level in rendered_levels):
            raise ValueError("proof expression contains unresolved constant universe levels")
        suffix = ".{" + ", ".join(level for level in rendered_levels if level is not None) + "}" if levels else ""
        return f"_root_.{name}{suffix}"
    if kind == "nat":
        return str(int(node.get("v", 0)))
    if kind == "str":
        return json.dumps(str(node.get("v", "")), ensure_ascii=False)
    if kind == "sort":
        level = _universe_level_expr(node.get("level"))
        if level is None:
            raise ValueError("proof expression contains an unresolved universe level")
        return f"(Sort ({level}))"
    if kind == "proj":
        index = node.get("i")
        if type(index) is not int or index < 0 or not isinstance(node.get("e"), dict):
            raise ValueError("malformed projection in extracted proof expression")
        return f"(({_render_kernel_expr(node['e'], ctx, fresh)}).{index + 1})"
    if kind == "app":
        fn_node, args = node.get("fn"), node.get("args")
        if not isinstance(fn_node, dict) or not isinstance(args, list):
            raise ValueError("malformed application in extracted proof expression")
        head = _render_kernel_expr(fn_node, ctx, fresh)
        if fn_node.get("k") in ("const", "bvar"):
            head = "@" + head
        rendered = [_render_kernel_expr(arg, ctx, fresh) for arg in args]
        return f"({head}{(' ' + ' '.join(rendered)) if rendered else ''})"
    if kind in ("lam", "forall"):
        raw_name = re.sub(r"[^A-Za-z_0-9]", "_", str(node.get("n", "x")))
        if not raw_name or not re.match(r"[A-Za-z_]", raw_name):
            raw_name = "x"
        name = f"morph_{raw_name}_{fresh[0]}"
        fresh[0] += 1
        domain, body = node.get("dom"), node.get("body")
        if not isinstance(domain, dict) or not isinstance(body, dict):
            raise ValueError("malformed binder in extracted proof expression")
        domain_s = _render_kernel_expr(domain, ctx, fresh)
        binder_info = str(node.get("bi", "default"))
        if binder_info == "implicit":
            binder = f"{{{name} : {domain_s}}}"
        elif binder_info == "strictImplicit":
            binder = f"⦃{name} : {domain_s}⦄"
        elif binder_info == "instImplicit":
            binder = f"[{name} : {domain_s}]"
        else:
            binder = f"({name} : {domain_s})"
        body_s = _render_kernel_expr(body, [name, *ctx], fresh)
        if kind == "lam":
            return f"(fun {binder} => {body_s})"
        return f"(∀ {binder}, {body_s})"
    if kind == "let":
        name = f"morph_let_{fresh[0]}"
        fresh[0] += 1
        ty, value, body = node.get("ty"), node.get("val"), node.get("body")
        if not all(isinstance(part, dict) for part in (ty, value, body)):
            raise ValueError("malformed let in extracted proof expression")
        ty_s = _render_kernel_expr(ty, ctx, fresh)
        value_s = _render_kernel_expr(value, ctx, fresh)
        body_s = _render_kernel_expr(body, [name, *ctx], fresh)
        return f"(let {name} : {ty_s} := {value_s}; {body_s})"
    raise ValueError(f"unsupported extracted proof expression node `{kind}`")


def _remap_proof_dag_constants(dag: dict[str, Any], mapping: dict[str, str]) -> dict[str, Any]:
    nodes = dag.get("nodes")
    if not isinstance(nodes, list):
        raise ValueError("malformed proof Expr DAG")
    copied = [dict(node) if isinstance(node, dict) else node for node in nodes]
    for node in copied:
        if isinstance(node, dict) and node.get("k") == "const" and node.get("n") in mapping:
            node["n"] = mapping[node["n"]]
    return {"root": dag.get("root"), "nodes": copied}


def _render_kernel_expr_dag(
    dag: dict[str, Any], ctx: list[str], fresh: list[int], *, share_threshold: int = 128,
    minimum_expansion: int = 5_000_000, max_emitted_bytes: int = 10_000_000,
) -> str:
    """Render a postorder Lean Expr DAG, sharing repeated app arguments with local lets."""
    nodes = dag.get("nodes")
    root = dag.get("root")
    if not isinstance(nodes, list) or not isinstance(root, int) or not (0 <= root < len(nodes)):
        raise ValueError("malformed proof Expr DAG root or node table")
    sizes: list[int] = []
    free_bvars: list[frozenset[int]] = []
    incoming = [0] * len(nodes)
    child_keys = {"fn", "dom", "body", "ty", "val", "e"}
    for index, node in enumerate(nodes):
        if not isinstance(node, dict) or node.get("k") in {"depth_limit", "node_limit"}:
            kind = node.get("k") if isinstance(node, dict) else "malformed"
            raise ValueError(f"proof Expr DAG is truncated or malformed ({kind})")
        refs = [node[k] for k in child_keys if k in node]
        if "args" in node:
            if not isinstance(node["args"], list):
                raise ValueError("malformed DAG application arguments")
            refs.extend(node["args"])
        if any(not isinstance(ref, int) or ref < 0 or ref >= index for ref in refs):
            raise ValueError("proof Expr DAG has a forward or invalid reference")
        for ref in refs:
            incoming[ref] += 1
        sizes.append(min(1_000_000_000, 1 + sum(sizes[ref] for ref in refs)))
        kind = node.get("k")
        if kind == "bvar":
            free_bvars.append(frozenset({int(node.get("i", -1))}))
        elif kind in {"fvar", "mvar"}:
            free_bvars.append(frozenset({-1}))
        elif kind in {"lam", "forall"}:
            domain_free = free_bvars[node["dom"]]
            body_free = free_bvars[node["body"]]
            free_bvars.append(domain_free | frozenset(i - 1 for i in body_free if i > 0))
        elif kind == "let":
            body_free = free_bvars[node["body"]]
            free_bvars.append(
                free_bvars[node["ty"]] | free_bvars[node["val"]]
                | frozenset(i - 1 for i in body_free if i > 0)
            )
        else:
            free_bvars.append(frozenset().union(*(free_bvars[r] for r in refs)))

    # Closed repeated nodes can be bound once around the whole expression.
    # Open nodes are deliberately excluded: the same de Bruijn index under
    # different binders can denote different variables.
    effective_share_threshold = share_threshold if sizes[root] >= minimum_expansion else 1_000_000_000
    globally_shared = {
        i for i, node in enumerate(nodes)
        if incoming[i] > 1 and not free_bvars[i] and node.get("k") not in {"const", "nat", "str", "sort"}
        and sizes[i] >= effective_share_threshold
    }
    global_names: dict[int, str] = {}

    def render(index: int, local_ctx: list[str], local_shared: dict[int, str] | None = None) -> str:
        node = nodes[index]
        kind = node.get("k")
        local_shared = local_shared or {}
        if index in local_shared:
            return local_shared[index]
        if index in global_names:
            return global_names[index]
        if kind == "bvar":
            i = node.get("i")
            if not isinstance(i, int) or i < 0 or i >= len(local_ctx):
                raise ValueError("proof DAG contains an unresolved de Bruijn variable")
            return local_ctx[i]
        if kind == "const":
            return _render_kernel_expr(node, local_ctx, fresh)
        if kind in {"nat", "str", "sort", "fvar", "mvar"}:
            return _render_kernel_expr(node, local_ctx, fresh)
        if kind == "proj":
            position, value = node.get("i"), node.get("e")
            if type(position) is not int or position < 0 or type(value) is not int:
                raise ValueError("malformed projection in proof DAG")
            return f"(({render(value, local_ctx, local_shared)}).{position + 1})"
        if kind == "app":
            fn_id, args = node.get("fn"), node.get("args")
            if not isinstance(fn_id, int) or not isinstance(args, list):
                raise ValueError("malformed DAG application")
            def visible_nodes(start: int) -> set[int]:
                seen: set[int] = set()
                stack = [start]
                while stack:
                    current = stack.pop()
                    if current in seen:
                        continue
                    seen.add(current)
                    item = nodes[current]
                    # Do not cross a binder body: its bvars belong to a
                    # different scope and are considered by its own apps.
                    keys = ("fn", "e") if item.get("k") == "app" or item.get("k") == "proj" else ("ty", "val") if item.get("k") == "let" else ()
                    refs = [item[key] for key in keys if key in item]
                    if item.get("k") == "app":
                        refs.extend(item.get("args", []))
                    if item.get("k") in {"lam", "forall"}:
                        refs.append(item["dom"])
                    stack.extend(refs)
                return seen

            occurrences: dict[int, int] = {}
            for arg in args:
                if not isinstance(arg, int) or arg < 0 or arg >= index:
                    raise ValueError("invalid application argument reference")
                for candidate in visible_nodes(arg):
                    occurrences[candidate] = occurrences.get(candidate, 0) + 1
            eligible = sorted(
                (candidate for candidate, count in occurrences.items()
                if count > 1 and sizes[candidate] >= effective_share_threshold
                 and nodes[candidate].get("k") not in {"const", "nat", "str", "sort", "bvar"}
                 and all(0 <= bvar < len(local_ctx) for bvar in free_bvars[candidate])),
                key=lambda candidate: (-sizes[candidate], candidate),
            )
            candidates: list[int] = []
            covered: set[int] = set()
            for candidate in eligible:
                if candidate not in covered:
                    candidates.append(candidate)
                    covered.update(visible_nodes(candidate))
            scoped = dict(local_shared)
            bindings: list[tuple[str, str]] = []
            for candidate in candidates:
                name = f"morph_shared_{fresh[0]}"
                fresh[0] += 1
                scoped[candidate] = name
            for candidate in candidates:
                name = scoped[candidate]
                value = render(candidate, local_ctx, local_shared)
                bindings.append((name, value))
            rendered_args = [render(arg, local_ctx, scoped) for arg in args]
            fn = render(fn_id, local_ctx, scoped)
            if nodes[fn_id].get("k") in ("const", "bvar"):
                fn = "@" + fn
            body = f"({fn}{(' ' + ' '.join(rendered_args)) if rendered_args else ''})"
            for name, value in reversed(bindings):
                body = f"(let {name} := {value}; {body})"
            return body
        if kind in {"lam", "forall"}:
            raw = re.sub(r"[^A-Za-z_0-9]", "_", str(node.get("n", "x")))
            name = f"morph_{raw}_{fresh[0]}"
            fresh[0] += 1
            domain = render(node["dom"], local_ctx)
            bi = node.get("bi", "default")
            binder = f"{{{name} : {domain}}}" if bi == "implicit" else f"⦃{name} : {domain}⦄" if bi == "strictImplicit" else f"[{name} : {domain}]" if bi == "instImplicit" else f"({name} : {domain})"
            binder_shared = {shared: value for shared, value in local_shared.items() if not free_bvars[shared]}
            body = render(node["body"], [name, *local_ctx], binder_shared)
            return f"(fun {binder} => {body})" if kind == "lam" else f"(∀ {binder}, {body})"
        if kind == "let":
            name = f"morph_let_{fresh[0]}"
            fresh[0] += 1
            binder_shared = {shared: value for shared, value in local_shared.items() if not free_bvars[shared]}
            return f"(let {name} : {render(node['ty'], local_ctx, local_shared)} := {render(node['val'], local_ctx, local_shared)}; {render(node['body'], [name, *local_ctx], binder_shared)})"
        raise ValueError(f"unsupported proof expression DAG node `{kind}`")

    shared_defs: list[tuple[str, str]] = []
    for index in sorted(globally_shared):
        name = f"morph_shared_{fresh[0]}"
        fresh[0] += 1
        global_names[index] = name
        shared_defs.append((name, ""))
    for index in sorted(globally_shared):
        name = global_names[index]
        # Temporarily render the definition itself, while references to other
        # selected nodes remain names. Topological order guarantees they exist.
        global_names.pop(index)
        value = render(index, ctx)
        global_names[index] = name
        shared_defs[sorted(globally_shared).index(index)] = (name, value)
    body = render(root, ctx)
    for name, value in reversed(shared_defs):
        body = f"(let {name} := {value}; {body})"
    if len(body.encode("utf-8")) > max_emitted_bytes:
        raise ValueError(f"emitted proof exceeded bounded byte budget ({max_emitted_bytes} bytes)")
    return body


def _proof_call(replay_name: str, telescope_arguments: list[str]) -> str:
    if not telescope_arguments:
        raise ValueError("empty extracted telescope")
    if any(not re.fullmatch(r"(?:[^\W\d]|_)[\w']*", a, flags=re.UNICODE) for a in telescope_arguments):
        raise ValueError("unsafe or unresolved telescope argument name")
    return f"(@MorphCertificate.{replay_name} {' '.join(telescope_arguments)})"


def _remap_proof_constants(node: Any, mapping: dict[str, str]) -> Any:
    """Copy and remap a serialized proof Expr without Python recursion depth limits."""
    if not mapping:
        return node
    if not isinstance(node, (dict, list)):
        return node
    root: dict[Any, Any] | list[Any] = {} if isinstance(node, dict) else []
    stack: list[tuple[Any, Any]] = [(node, root)]
    while stack:
        source, target = stack.pop()
        if isinstance(source, dict):
            for key, value in source.items():
                if isinstance(value, dict):
                    child: dict[Any, Any] = {}
                    target[key] = child
                    stack.append((value, child))
                elif isinstance(value, list):
                    child_list: list[Any] = [None] * len(value)
                    target[key] = child_list
                    stack.append((value, child_list))
                else:
                    target[key] = value
            if target.get("k") == "const" and target.get("n") in mapping:
                target["n"] = mapping[target["n"]]
        else:
            for index, value in enumerate(source):
                if isinstance(value, dict):
                    child = {}
                    target[index] = child
                    stack.append((value, child))
                elif isinstance(value, list):
                    child_list = [None] * len(value)
                    target[index] = child_list
                    stack.append((value, child_list))
                else:
                    target[index] = value
    return root


def _constants_in_expr(node: Any) -> set[str]:
    names: set[str] = set()
    pending = [node]
    while pending:
        current = pending.pop()
        if isinstance(current, dict):
            if current.get("k") == "const" and "n" in current:
                names.add(str(current["n"]))
            pending.extend(current.values())
        elif isinstance(current, list):
            pending.extend(current)
    return names


def _syntax_head(node: LeanExprSyntaxNode) -> tuple[str | None, tuple[LeanExprSyntaxNode, ...]]:
    if node.kind != "app" or not node.children or node.children[0].kind != "const":
        return None, ()
    return node.children[0].name, node.children[1:]


def _typed_map_applications_with_scope(value: Any, scope: tuple[str, ...] | list[str]):
    """Yield each exact typed map with the binders visible at its AST position."""
    if isinstance(value, TypedMapApplicationExpr):
        yield value, tuple(scope)
        return
    if isinstance(value, Quantifier):
        yield from _typed_map_applications_with_scope(value.var_type, scope)
        yield from _typed_map_applications_with_scope(value.body, (*scope, value.var))
        return
    if is_dataclass(value):
        for descriptor in fields(value):
            if descriptor.name != "span":
                yield from _typed_map_applications_with_scope(getattr(value, descriptor.name), scope)
    elif isinstance(value, (tuple, list)):
        for item in value:
            yield from _typed_map_applications_with_scope(item, scope)


def _validate_typed_map_application(
    node: TypedMapApplicationExpr, scope: tuple[str, ...] | list[str]
) -> None:
    allowed_funlike = {
        "DFunLike", "LinearMap", "MonoidHom", "RingHom", "RingEquiv", "LinearEquiv", "AlgHom",
    }
    root, arguments = _syntax_head(node.function)
    if root == "DFunLike.coe":
        if node.map_kind not in allowed_funlike or len(arguments) != 5:
            raise ValueError("typed DFunLike application has an unsupported family or arity")
        if node.map_kind != "DFunLike":
            map_head, _ = _syntax_head(arguments[0])
            if map_head is None and arguments[0].kind == "const":
                map_head = arguments[0].name
            if map_head is None or not (map_head == node.map_kind or map_head.endswith("." + node.map_kind)):
                raise ValueError("typed DFunLike family does not match its exact map type")
    elif root == "Equiv.toFun":
        if node.map_kind != "Equiv" or len(arguments) != 3:
            raise ValueError("typed Equiv application has an unsupported shape")
    else:
        raise ValueError("typed map function is not an exact supported coercion")

    expected_dependencies = list(LeanExprDecoder._syntax_local_dependencies(node.function))
    for identity in LeanExprDecoder._syntax_local_dependencies(node.argument):
        if identity not in expected_dependencies:
            expected_dependencies.append(identity)
    if tuple(expected_dependencies) != node.local_dependencies:
        raise ValueError("typed map local dependency identities do not match the expression")
    missing = set(node.local_dependencies) - set(scope)
    if missing:
        raise ValueError(
            "typed map references locals outside its decoded scope: "
            + ", ".join(sorted(missing))
        )


def _validate_typed_map_refinement_boundary(decoded: DecodedStatement) -> None:
    """Check the exact typed node shape before Lean performs statement defeq.

    This validates the executable frontend's reified shape and scope. Lean's
    type comparison and kernel proof check establish statement equivalence and
    replay for a receipt; neither turns this syntax node into a proved Python
    semantic refinement. This check cannot issue a certificate on its own.
    """
    if decoded.conclusion is None:
        raise ValueError("typed map refinement has no decoded proposition")
    binders_by_name = {binder.name: binder for binder in decoded.binders}
    assumptions_by_name = {assumption.name: assumption for assumption in decoded.assumptions}
    scope: list[str] = []
    scoped_nodes: list[tuple[TypedMapApplicationExpr, tuple[str, ...]]] = []
    for identity in decoded.telescope_arguments:
        binder = binders_by_name.get(identity)
        if binder is not None:
            scoped_nodes.extend(_typed_map_applications_with_scope(binder.ty, scope))
        assumption = assumptions_by_name.get(identity)
        if assumption is not None:
            scoped_nodes.extend(_typed_map_applications_with_scope(assumption.prop, scope))
        scope.append(identity)
    if decoded.conclusion is not None:
        scoped_nodes.extend(_typed_map_applications_with_scope(decoded.conclusion, scope))
    if not scoped_nodes:
        raise ValueError("typed map hazard has no corresponding typed application node in the decoded statement")
    if len(decoded.telescope_arguments) != len(set(decoded.telescope_arguments)):
        raise ValueError("typed map refinement has duplicate telescope identities")
    for node, scope in scoped_nodes:
        _validate_typed_map_application(node, scope)


def _validate_serialized_syntax_boundary(value: Any) -> None:
    """Require every retained Lean syntax node to survive strict IR serialization.

    This protects the syntax payload between Python decoding and normal Lean
    emission. It deliberately establishes structural fidelity only; Lean
    statement defeq and kernel checking remain separate required gates.
    """
    if isinstance(value, LeanExprSyntaxNode):
        restored = LeanExprSyntaxNode.from_dict(value.to_dict())
        if restored != value:
            raise ValueError("serialized Lean syntax failed exact IR round-trip")
        return
    if is_dataclass(value):
        for descriptor in fields(value):
            if descriptor.name != "span":
                _validate_serialized_syntax_boundary(getattr(value, descriptor.name))
    elif isinstance(value, (tuple, list)):
        for item in value:
            _validate_serialized_syntax_boundary(item)


def _decode_supported_ir(extracted: ExtractedDeclaration, theorem_name: str) -> tuple[DecodedStatement, ProofIR]:
    decoded = decode_lean_declaration(extracted)
    _validate_serialized_syntax_boundary(decoded)
    structured_syntax_only = (
        bool(decoded.structured_syntax_terms)
        and set(decoded.opaque_terms) == set(decoded.structured_syntax_terms)
        and "UNINTERPRETED_LEAN_EXPR_OUTSIDE_SEMANTIC_MODEL" in decoded.semantic_hazards
    )
    if (not decoded.fully_decoded and not structured_syntax_only) or decoded.conclusion is None:
        raise ValueError("target statement contains unsupported opaque syntax")
    if "TYPED_MAP_APPLICATION_OUTSIDE_CERT_FRAGMENT" in decoded.semantic_hazards:
        _validate_typed_map_refinement_boundary(decoded)
    unsupported_hazards = set(decoded.semantic_hazards) - {
        "NAT_CARD_OUTSIDE_CERT_FRAGMENT",
        "FINTYPE_CARD_OUTSIDE_CERT_FRAGMENT",
        "TENSOR_PRODUCT_TMUL_OUTSIDE_CERT_FRAGMENT",
        "LINEAR_MAP_RTENSOR_OUTSIDE_CERT_FRAGMENT",
        "TYPED_MAP_APPLICATION_OUTSIDE_CERT_FRAGMENT",
        "CLASSICAL_CHOICE_AXIOM",
        "UNINTERPRETED_LEAN_EXPR_OUTSIDE_SEMANTIC_MODEL",
    }
    if unsupported_hazards:
        raise ValueError("target statement retains unsupported semantic hazards: " + ", ".join(sorted(unsupported_hazards)))
    if not decoded.telescope_arguments:
        raise ValueError("decoded telescope mapping is missing")
    return decoded, _make_ir(decoded, theorem_name)


def _reextract_bundle(
    workspace: Path, supplied_declarations: list[ExtractedDeclaration]
) -> list[ExtractedDeclaration]:
    if not supplied_declarations:
        raise ValueError("certificate bundle is empty")
    source = supplied_declarations[0]
    for item in supplied_declarations:
        if not item.has_value or (item.value_expr is None and item.value_expr_dag is None):
            raise ValueError(f"{item.name}: source extraction has no proof term")
    if not source.source_file:
        raise ValueError("source provenance is missing")
    source_file = Path(source.source_file).resolve()
    if not _inside(source_file, workspace) or not source_file.is_file():
        raise ValueError("source file is outside the isolated workspace or unavailable")
    if len({item.name for item in supplied_declarations}) != len(supplied_declarations):
        raise ValueError("certificate bundle contains duplicate declaration names")
    if any(
        not item.source_file or Path(item.source_file).resolve() != source_file
        for item in supplied_declarations
    ):
        raise ValueError("certificate bundle declarations must share one pinned source file")
    source_text = source_file.read_text(encoding="utf-8")
    names = [item.name for item in supplied_declarations]
    fresh = extract_declarations(
        names,
        workspace,
        profile=PROFILE_MATHLIB,
        lean_source=source_text,
        source_file=str(source_file),
        timeout=180,
        value_depth=512,
        include_transitive_deps=True,
        proof_dag=True,
    )
    if len(fresh) != len(names) or any(not item.ok for item in fresh):
        raise ValueError("fresh Lean extraction did not return every certificate bundle declaration")
    by_name = {declaration.name: declaration for declaration in fresh}
    for supplied in supplied_declarations:
        actual = by_name.get(supplied.name)
        if actual is None:
            raise ValueError(f"fresh Lean extraction omitted `{supplied.name}`")
        if not supplied.has_value or (supplied.value_expr is None and supplied.value_expr_dag is None):
            raise ValueError(f"{supplied.name}: source extraction has no proof term")
        if supplied.statement_digest != actual.statement_digest:
            raise ValueError(f"{supplied.name}: mutated statement digest does not match fresh Lean extraction")
        if supplied.type_expr != actual.type_expr:
            raise ValueError(f"{supplied.name}: mutated statement expression does not match fresh Lean extraction")
        if supplied.dependency_digest != actual.dependency_digest:
            raise ValueError(f"{supplied.name}: mutated dependency receipt does not match fresh Lean extraction")
        if supplied.type_deps != actual.type_deps or supplied.proof_deps != actual.proof_deps:
            raise ValueError(f"{supplied.name}: mutated dependency lists do not match fresh Lean extraction")
        if supplied.axioms != actual.axioms or not actual.clean_axioms:
            raise ValueError(f"{supplied.name}: axiom receipt does not match fresh Lean kernel extraction")
        supplied_expr_hash = supplied.proof_expr_hash
        if supplied_expr_hash and actual.proof_expr_hash and supplied_expr_hash != actual.proof_expr_hash:
            raise ValueError(f"{supplied.name}: mutated proof expression identity does not match fresh Lean extraction")
        if supplied.value_expr_dag is not None:
            if supplied.value_expr_dag != actual.value_expr_dag or supplied.proof_digest != actual.proof_digest:
                raise ValueError(f"{supplied.name}: mutated proof Expr DAG does not match fresh Lean extraction")
        elif supplied.value_expr is not None and not supplied_expr_hash:
            if actual.proof_expr_hash or supplied.value_expr != actual.value_expr:
                raise ValueError(f"{supplied.name}: proof expression lacks a fresh identity binding")
        if supplied.type_pp != actual.type_pp or supplied.toolchain != actual.toolchain:
            raise ValueError(f"{supplied.name}: source rendering or pinned toolchain does not match fresh extraction")
    return fresh


def reconstruct_and_kernel_check(
    workspace: Path,
    source: ExtractedDeclaration,
    *,
    bundle: list[ExtractedDeclaration] | None = None,
    structured_statement: bool = False,
) -> KernelCertificateResult:
    """Replay a fresh declaration bundle through MORPH and check it in Lean.

    The bundle determines which mutually dependent declarations receive
    reconstructed replay proofs. Its declarations are freshly re-extracted
    from one pinned source file before any replay or receipt is issued.
    """
    code = ""
    dependency_cache_hits = 0
    dependency_cache_misses = 0
    transitive_extraction_seconds = 0.0
    try:
        supplied_by_name = {item.name: item for item in (bundle or [])}
        supplied_by_name[source.name] = source
        supplied_bundle = list(supplied_by_name.values())
        if not source.source_file:
            raise ValueError("source provenance is missing")
        source_file = Path(source.source_file).resolve()
        if not _inside(source_file, workspace) or not source_file.is_file():
            raise ValueError("source file is outside the isolated workspace or unavailable")
        source_hash = hashlib.sha256(source_file.read_bytes()).hexdigest()
        extraction_started = time.monotonic()
        fresh = _reextract_bundle(workspace, supplied_bundle)
        transitive_extraction_seconds = time.monotonic() - extraction_started
        by_name = {declaration.name: declaration for declaration in fresh}
        replay_names = {name: _replay_name(name) for name in by_name}
        emitted_names = {name: _emitted_name(name) for name in by_name}
        statement_alias_names = {
            name: emitted_names[name] + "_statement" for name in by_name
        }
        selected: list[str] = []
        visited: set[str] = set()
        visiting: set[str] = set()

        def visit(name: str) -> None:
            if name in visited:
                return
            if name in visiting:
                raise ValueError(f"cyclic proof dependency inside certificate bundle at `{name}`")
            visiting.add(name)
            for dependency in by_name[name].proof_deps:
                if dependency in by_name:
                    visit(dependency)
            visiting.remove(name)
            visited.add(name)
            selected.append(name)

        visit(source.name)
        if not selected:
            raise ValueError("certificate bundle produced no replay declarations")
        source_text = source_file.read_text(encoding="utf-8")
        imports_in_source = sorted(set(re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)", source_text, re.MULTILINE)))
        environment_digest = _environment_digest(workspace, source_file, PROFILE_MATHLIB, imports_in_source)
        cache_keys: dict[str, str] = {}
        for name in selected:
            declaration = by_name[name]
            key = _transitive_cache_key(environment_digest, by_name[name])
            cache_keys[name] = key
            fresh_closure = sorted(set(declaration.transitive_proof_deps))
            if not fresh_closure:
                raise ValueError(f"{name}: fresh transitive dependency audit is empty")
            if not set(declaration.proof_deps) <= set(fresh_closure):
                raise ValueError(f"{name}: fresh transitive extraction omitted a direct proof dependency")
            cached_closure = _read_transitive_cache(key, declaration)
            if cached_closure == fresh_closure:
                dependency_cache_hits += 1
            else:
                dependency_cache_misses += 1
                if key in _TRANSITIVE_DEPENDENCY_CACHE:
                    _TRANSITIVE_DEPENDENCY_CACHE.pop(key, None)
                _write_transitive_cache(key, fresh_closure)
            declaration.transitive_proof_deps = fresh_closure
        if hashlib.sha256(source_file.read_bytes()).hexdigest() != source_hash:
            raise ValueError("pinned source changed during transitive dependency extraction")
        source_module = _module_import_for_source(source_file, workspace)
        if source_module is None:
            raise ValueError("source module cannot be uniquely identified by its pinned file digest")
        registry = TheoremRegistry(workspace, profile=PROFILE_MATHLIB)
        imports = {source_module}
        module_parts: list[str] = []
        expected_dependencies: dict[str, tuple[str, ...]] = {}
        output_hashes: dict[str, str] = {}

        for name in selected:
            extracted = by_name[name]
            if extracted.value_expr is None and extracted.value_expr_dag is None:
                raise ValueError(f"{name}: complete proof term unavailable")
            if extracted.value_expr_dag is None and "depth_limit" in json.dumps(extracted.value_expr):
                raise ValueError(f"{name}: proof expression is truncated")
            if not extracted.clean_axioms:
                raise ValueError(f"{name}: source proof contains an unacceptable axiom")
            theorem_name = emitted_names[name].rsplit(".", 1)[-1]
            if structured_statement:
                ir = ProofIR(
                    theorem_name=theorem_name, binders=[], assumptions=[],
                    conclusion=decode_structured_lean_statement(extracted),
                    frontend="lean-structured-statement",
                )
                telescope = []
            else:
                decoded, ir = _decode_supported_ir(extracted, theorem_name)
                telescope = decoded.telescope_arguments
            replay_leaf = replay_names[name].rsplit(".", 1)[-1]
            expected = set(extracted.proof_deps)
            remap: dict[str, str] = {}
            for prior in selected:
                if prior == name:
                    break
                if prior in expected:
                    generated = replay_names[prior]
                    remap[prior] = generated
                    expected.remove(prior)
                    expected.add(generated)
            proof_expr = _remap_proof_dag_constants(extracted.value_expr_dag, remap) if extracted.value_expr_dag is not None else _remap_proof_constants(extracted.value_expr, remap)
            # `proof_deps` comes from the fresh Lean environment extraction and
            # is digest-checked with the bundle. Use that authoritative
            # dependency set instead of recursively rescanning a potentially
            # very deep serialized proof tree after remapping.
            remaining_original_targets = (set(selected) & set(extracted.proof_deps)) - set(remap)
            if remaining_original_targets:
                raise ValueError(
                    "original target theorem reference remains in reconstructed proof term: "
                    + ", ".join(sorted(remaining_original_targets))
                )
            proof_term = _render_kernel_expr_dag(proof_expr, [], [0]) if extracted.value_expr_dag is not None else _render_kernel_expr(proof_expr, [], [0])
            exact_type = _render_kernel_expr(extracted.type_expr, [], [0])
            replay_source = _replay_declaration(replay_leaf, exact_type, proof_term)
            expected_dependencies[name] = tuple(sorted(expected))
            proof_term = _proof_call(replay_leaf, telescope) if telescope else f"@MorphCertificate.{replay_leaf}"
            alias_leaf = statement_alias_names[name].rsplit(".", 1)[-1]
            emitted = emit_lean(
                ir,
                registry,
                verified_proof_term=proof_term,
                statement_alias_name=alias_leaf,
            )
            imports.update(line.split(maxsplit=1)[1] for line in emitted.code.splitlines() if line.startswith("import "))
            emitted_source = "\n".join(
                line for line in emitted.code.splitlines() if not line.startswith("import ")
            )
            module_parts.extend((replay_source, emitted_source))
            output_hashes[name] = ir.canonical_statement_hash()

        header = "\n".join(f"import {item}" for item in sorted(imports))
        # Exact replay of large elaborated Expr DAGs can exceed Lean's default
        # heartbeat budget while checking the proof term. This only removes the
        # resource cap for this isolated verification compilation; it changes
        # no kernel rules, assumptions, or certificate predicates.
        code = header + "\n\nset_option maxHeartbeats 0\n\nnamespace MorphCertificate\n"
        for part in module_parts:
            if part.startswith("theorem replay_"):
                code += part + "\n"
            else:
                code += "end MorphCertificate\n\n" + part + "\n\nnamespace MorphCertificate\n"
        code += "end MorphCertificate\n"
        generated_hash = hashlib.sha256(code.encode()).hexdigest()
        requested = [replay_names[name] for name in selected]
        requested.extend(emitted_names[name] for name in selected)
        requested.extend(statement_alias_names[name] for name in selected)
        verified = extract_declarations(
            requested,
            workspace,
            profile=PROFILE_MATHLIB,
            lean_source=code,
            timeout=600,
            value_depth=512,
            include_transitive_deps=True,
            compare_type_pairs=[
                (name, replay_names[name])
                for name in selected
            ],
            compare_type_value_pairs=[
                (name, statement_alias_names[name])
                for name in selected
            ] + [
                (emitted_names[name], statement_alias_names[name])
                for name in selected
            ],
        )
        if len(verified) != len(requested) or any(not item.ok for item in verified):
            comparison_map = verified[0].type_comparisons if verified else {}
            errors_list = [item.error or "Lean failed to extract reconstructed theorem" for item in verified]
            for name in selected:
                key = f"{name}|{statement_alias_names[name]}"
                comparison = comparison_map.get(key)
                if comparison is not None:
                    errors_list.append(
                        f"{name}: source-to-emitted statement comparison "
                        f"syntax_equal={comparison.get('syntax_equal')}, "
                        f"definitional_equal={comparison.get('definitional_equal')}, "
                        f"(source universes={comparison.get('left_universes')}, "
                        f"emitted universes={comparison.get('right_universes')})"
                    )
            errors = tuple(errors_list)
            return KernelCertificateResult(False, generated_lean=code, errors=errors)

        by_verified = {item.name: item for item in verified}
        receipts: list[KernelCertificateReceipt] = []
        for name in selected:
            replay_name = replay_names[name]
            replayed = by_verified.get(replay_name)
            emitted_name = emitted_names[name]
            statement_alias_name = statement_alias_names[name]
            emitted_check = by_verified.get(emitted_name)
            statement_alias = by_verified.get(statement_alias_name)
            if replayed is None or emitted_check is None or statement_alias is None:
                raise ValueError("Lean extraction omitted a replay or emitted theorem audit")
            if not replayed.clean_axioms or not emitted_check.clean_axioms or not statement_alias.clean_axioms:
                raise ValueError(f"{name}: reconstructed theorem depends on a forbidden axiom")
            expected = expected_dependencies[name]
            actual_dependencies = set(replayed.proof_deps)
            direct_differences = set(expected) ^ actual_dependencies
            if set(selected) & set(replayed.proof_deps):
                raise ValueError(f"{name}: replayed proof contains an original bundled theorem dependency")
            if not extracted.transitive_proof_deps:
                raise ValueError(f"{name}: transitive proof dependency audit is unavailable")
            if not replayed.transitive_proof_deps:
                transitive_replay = extract_declarations(
                    [replay_name],
                    workspace,
                    profile=PROFILE_MATHLIB,
                    lean_source=code,
                    timeout=240,
                    value_depth=512,
                    include_transitive_deps=True,
                    dependency_only=True,
                )
                if len(transitive_replay) != 1 or not transitive_replay[0].ok:
                    detail = transitive_replay[0].error if transitive_replay else "no extraction result"
                    raise ValueError(f"{name}: replay transitive dependency audit failed: {detail}")
                replayed.transitive_proof_deps = transitive_replay[0].transitive_proof_deps
            if not replayed.transitive_proof_deps:
                raise ValueError(f"{name}: replay transitive dependency audit is empty")
            if set(selected) & set(replayed.transitive_proof_deps):
                raise ValueError(f"{name}: transitive replay dependency contains an original bundled theorem")
            normalized_source_transitive = {
                remap.get(dependency, dependency)
                for dependency in extracted.transitive_proof_deps
            }
            transitive_differences = normalized_source_transitive ^ set(replayed.transitive_proof_deps)
            if not set(extracted.proof_deps) <= set(extracted.transitive_proof_deps):
                raise ValueError(f"{name}: source transitive dependency audit omitted a direct dependency")
            if not set(replayed.proof_deps) <= set(replayed.transitive_proof_deps):
                raise ValueError(f"{name}: replay transitive dependency audit omitted a direct dependency")
            allowed_emitted_dependencies = set(emitted_check.type_deps) | {replay_name}
            emitted_proof_dependencies = set(emitted_check.proof_deps)
            if (
                replay_name not in emitted_proof_dependencies
                or not emitted_proof_dependencies - {replay_name} <= set(emitted_check.type_deps)
            ):
                raise ValueError(
                    f"{name}: emitted theorem dependencies {sorted(emitted_check.proof_deps)} "
                    f"do not equal statement dependencies plus replay certificate `{replay_name}`"
                )
            comparison_key = f"{name}|{replay_name}"
            comparison = replayed.type_comparisons.get(comparison_key)
            if comparison is None or "error" in comparison:
                raise ValueError(f"{name}: Lean statement comparison result is missing or malformed")
            if not comparison.get("definitional_equal", False):
                raise ValueError(
                    f"{name}: Lean definitional equality rejected replayed statement after universe alignment "
                    f"(syntax_equal={comparison.get('syntax_equal')}, "
                    f"source_universes={comparison.get('left_universes')}, "
                    f"replay_universes={comparison.get('right_universes')})"
                )
            emitted_comparison_key = f"{name}|{statement_alias_name}"
            emitted_comparison = replayed.type_comparisons.get(emitted_comparison_key)
            if emitted_comparison is None or "error" in emitted_comparison:
                raise ValueError(f"{name}: Lean source-to-emitted statement comparison is missing or malformed")
            if not emitted_comparison.get("definitional_equal", False):
                raise ValueError(
                    f"{name}: emitted MORPH statement is not definitionally equal to the source statement "
                    f"(syntax_equal={emitted_comparison.get('syntax_equal')}, "
                    f"source_universes={emitted_comparison.get('left_universes')}, "
                    f"emitted_universes={emitted_comparison.get('right_universes')})"
                )
            emitted_alias_key = f"{emitted_name}|{statement_alias_name}"
            emitted_alias_comparison = replayed.type_comparisons.get(emitted_alias_key)
            if emitted_alias_comparison is None or "error" in emitted_alias_comparison:
                raise ValueError(f"{name}: emitted theorem-to-alias comparison is missing or malformed")
            if not emitted_alias_comparison.get("definitional_equal", False):
                raise ValueError(f"{name}: emitted theorem type differs from its explicit statement alias")
            payload = {
                "declaration": name,
                "source_statement_digest": by_name[name].statement_digest,
                "emitted_statement_hash": output_hashes[name],
                "source_proof_digest": by_name[name].proof_digest,
                "source_dependency_digest": by_name[name].dependency_digest,
                "replayed_dependencies": tuple(sorted(replayed.proof_deps)),
                "emitted_dependencies": tuple(sorted(emitted_check.proof_deps)),
                "axioms": tuple(sorted(set(replayed.axioms) | set(emitted_check.axioms))),
                "toolchain": by_name[name].toolchain,
                "source_file_sha256": source_hash,
                "generated_file_sha256": generated_hash,
                "lean_exit_code": 0,
                "source_dependencies": tuple(sorted(extracted.proof_deps)),
                "source_transitive_dependencies": tuple(sorted(extracted.transitive_proof_deps)),
                "replayed_transitive_dependencies": tuple(sorted(replayed.transitive_proof_deps)),
                "dependency_differences": tuple(sorted(
                    [*direct_differences]
                    + [f"transitive:{dep}" for dep in (
                        transitive_differences
                    )]
                )),
                "statement_syntax_equal": bool(comparison.get("syntax_equal", False)),
                "statement_definitional_equal": bool(comparison.get("definitional_equal", False)),
                "source_universe_arity": int(comparison.get("left_universes", 0)),
                "replay_universe_arity": int(comparison.get("right_universes", 0)),
                "source_emitted_statement_syntax_equal": bool(emitted_comparison.get("syntax_equal", False)),
                "source_emitted_statement_definitional_equal": bool(emitted_comparison.get("definitional_equal", False)),
                "emitted_universe_arity": int(emitted_comparison.get("right_universes", 0)),
            }
            receipt = _issue_receipt(payload)
            if not validate_kernel_receipt(receipt):
                raise ValueError("internal kernel receipt integrity check failed")
            receipts.append(receipt)
        return KernelCertificateResult(
            True,
            tuple(receipts),
            generated_lean=code,
            dependency_cache_hits=dependency_cache_hits,
            dependency_cache_misses=dependency_cache_misses,
            transitive_extraction_seconds=transitive_extraction_seconds,
        )
    except Exception as exc:  # fail closed at the certificate boundary
        return KernelCertificateResult(
            False,
            generated_lean=code,
            errors=(f"{type(exc).__name__}: {exc}",),
            dependency_cache_hits=dependency_cache_hits,
            dependency_cache_misses=dependency_cache_misses,
            transitive_extraction_seconds=transitive_extraction_seconds,
        )
