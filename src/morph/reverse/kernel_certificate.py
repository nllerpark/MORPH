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

DEFAULT_MAX_DAG_NODES = 200_000
DEFAULT_MAX_DAG_EDGES = 1_000_000
DEFAULT_MAX_DAG_DEPTH = 4_096
DEFAULT_MAX_EMITTED_BYTES = 10_000_000
DEFAULT_MAX_RENDER_WORK = 2_000_000
DEFAULT_MAX_BUNDLE_BYTES = 20_000_000
DEFAULT_MAX_LEVEL_DEPTH = 256
DEFAULT_MAX_LEVEL_NODES = 4_096
DEFAULT_MAX_LEVEL_BYTES = 65_536
_LOG10_2 = 0.3010299956639812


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


def _utf8_len(text: str) -> int:
    return len(text.encode("utf-8"))


def _render_universe_level_bounded(
    level: Any,
    *,
    max_depth: int = DEFAULT_MAX_LEVEL_DEPTH,
    max_nodes: int = DEFAULT_MAX_LEVEL_NODES,
    max_bytes: int = DEFAULT_MAX_LEVEL_BYTES,
) -> str | None:
    """Iteratively render a Lean universe level JSON tree within strict resource caps."""
    if not isinstance(level, dict):
        return None
    if max_depth < 1 or max_nodes < 1 or max_bytes < 0:
        raise ValueError("invalid universe level resource budget")

    # Stack entries: ("eval", node, depth) or ("join", kind)
    work_stack: list[tuple[Any, ...]] = [("eval", level, 1)]
    results: list[tuple[str, int]] = []
    visited_nodes = 0
    active_bytes = 0

    while work_stack:
        frame = work_stack.pop()
        tag = frame[0]
        if tag == "eval":
            node, depth = frame[1], frame[2]
            if depth > max_depth:
                raise ValueError(f"universe level exceeded bounded depth ({max_depth})")
            visited_nodes += 1
            if visited_nodes > max_nodes:
                raise ValueError(f"universe level exceeded bounded work budget ({max_nodes} nodes)")
            if not isinstance(node, dict):
                return None
            kind = node.get("k")
            if kind == "zero":
                if active_bytes + 1 > max_bytes:
                    raise ValueError(f"emitted proof exceeded bounded byte budget ({max_bytes} bytes)")
                results.append(("0", 1))
                active_bytes += 1
            elif kind == "param":
                raw_name = node.get("n")
                if not isinstance(raw_name, str) or not raw_name or not raw_name.replace("_", "a").isalnum():
                    return None
                if len(raw_name) > max_bytes:
                    raise ValueError(f"emitted proof exceeded bounded byte budget ({max_bytes} bytes)")
                nbytes = _utf8_len(raw_name)
                if active_bytes + nbytes > max_bytes:
                    raise ValueError(f"emitted proof exceeded bounded byte budget ({max_bytes} bytes)")
                results.append((raw_name, nbytes))
                active_bytes += nbytes
            elif kind == "succ":
                work_stack.append(("join", "succ"))
                work_stack.append(("eval", node.get("of"), depth + 1))
            elif kind in ("max", "imax"):
                work_stack.append(("join", kind))
                work_stack.append(("eval", node.get("b"), depth + 1))
                work_stack.append(("eval", node.get("a"), depth + 1))
            else:
                return None
        else:
            kind = frame[1]
            if kind == "succ":
                inner, inner_b = results.pop()
                active_bytes -= inner_b
                total_b = inner_b + 6  # "(" + inner + " + 1)"
                if active_bytes + total_b > max_bytes:
                    raise ValueError(f"emitted proof exceeded bounded byte budget ({max_bytes} bytes)")
                rendered = f"({inner} + 1)"
                results.append((rendered, total_b))
                active_bytes += total_b
            else:
                right, right_b = results.pop()
                left, left_b = results.pop()
                active_bytes -= left_b + right_b
                overhead = len(kind) + 6  # f"{kind} ({left}) ({right})"
                total_b = overhead + left_b + right_b
                if active_bytes + total_b > max_bytes:
                    raise ValueError(f"emitted proof exceeded bounded byte budget ({max_bytes} bytes)")
                rendered = f"{kind} ({left}) ({right})"
                results.append((rendered, total_b))
                active_bytes += total_b

    if len(results) != 1:
        return None
    return results[0][0]


def _render_nat_literal(value: Any, max_bytes: int) -> str:
    if type(value) is not int or value < 0:
        raise ValueError("proof expression contains a malformed natural literal")
    if value == 0:
        if 1 > max_bytes:
            raise ValueError(f"emitted proof exceeded bounded byte budget ({max_bytes} bytes)")
        return "0"
    # Sound lower bound on decimal digit count before calling str(value).
    min_digits = int((value.bit_length() - 1) * _LOG10_2) + 1
    if min_digits > max_bytes:
        raise ValueError(f"emitted proof exceeded bounded byte budget ({max_bytes} bytes)")
    rendered = str(value)
    if len(rendered) > max_bytes:
        raise ValueError(f"emitted proof exceeded bounded byte budget ({max_bytes} bytes)")
    return rendered


def _render_str_literal(value: Any, max_bytes: int) -> str:
    if not isinstance(value, str):
        raise ValueError("proof expression contains a malformed string literal")
    # Every Python codepoint encodes to at least 1 UTF-8 byte, plus 2 quotes.
    if len(value) + 2 > max_bytes:
        raise ValueError(f"emitted proof exceeded bounded byte budget ({max_bytes} bytes)")
    rendered = json.dumps(value, ensure_ascii=False)
    if _utf8_len(rendered) > max_bytes:
        raise ValueError(f"emitted proof exceeded bounded byte budget ({max_bytes} bytes)")
    return rendered


def _render_const_node(node: dict[str, Any], max_bytes: int) -> str:
    raw_name = node.get("n")
    if not isinstance(raw_name, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9'.]*", raw_name):
        raise ValueError("proof expression contains an unsafe constant name")
    base_bytes = 7 + _utf8_len(raw_name)  # "_root_." + name
    if base_bytes > max_bytes:
        raise ValueError(f"emitted proof exceeded bounded byte budget ({max_bytes} bytes)")
    levels = node.get("ls", [])
    if not isinstance(levels, list):
        raise ValueError("proof expression contains malformed universe levels")
    if not levels:
        return f"_root_.{raw_name}"
    # ".{" + level0 + ", " + ... + "}" -> at least 3 + len(levels) + 2*(len(levels)-1) bytes
    min_suffix = 3 + len(levels) + 2 * (len(levels) - 1)
    if base_bytes + min_suffix > max_bytes:
        raise ValueError(f"emitted proof exceeded bounded byte budget ({max_bytes} bytes)")
    rendered_levels: list[str] = []
    used = base_bytes + 3  # "_root_." + name + ".{" + "}"
    for idx, level in enumerate(levels):
        sep_cost = 2 if idx > 0 else 0
        remaining = max_bytes - used - sep_cost
        if remaining < 1:
            raise ValueError(f"emitted proof exceeded bounded byte budget ({max_bytes} bytes)")
        rendered_level = _render_universe_level_bounded(
            level,
            max_bytes=min(DEFAULT_MAX_LEVEL_BYTES, remaining),
        )
        if rendered_level is None:
            raise ValueError("proof expression contains unresolved constant universe levels")
        used += sep_cost + _utf8_len(rendered_level)
        if used > max_bytes:
            raise ValueError(f"emitted proof exceeded bounded byte budget ({max_bytes} bytes)")
        rendered_levels.append(rendered_level)
    return f"_root_.{raw_name}.{{{', '.join(rendered_levels)}}}"


def _render_sort_node(node: dict[str, Any], max_bytes: int) -> str:
    overhead = 8  # "(Sort (" + "))"
    if overhead >= max_bytes:
        raise ValueError(f"emitted proof exceeded bounded byte budget ({max_bytes} bytes)")
    level = _render_universe_level_bounded(
        node.get("level"),
        max_bytes=min(DEFAULT_MAX_LEVEL_BYTES, max_bytes - overhead),
    )
    if level is None:
        raise ValueError("proof expression contains an unresolved universe level")
    rendered = f"(Sort ({level}))"
    if _utf8_len(rendered) > max_bytes:
        raise ValueError(f"emitted proof exceeded bounded byte budget ({max_bytes} bytes)")
    return rendered


def _format_binder(name: str, domain: str, binder_info: Any) -> str:
    if binder_info == "implicit":
        return f"{{{name} : {domain}}}"
    if binder_info == "strictImplicit":
        return f"⦃{name} : {domain}⦄"
    if binder_info == "instImplicit":
        return f"[{name} : {domain}]"
    return f"({name} : {domain})"


def _binder_wrapper_bytes(kind: str, name_bytes: int, binder_info: Any) -> int:
    # "{name : dom}" / "[name : dom]" / "(name : dom)" -> 5 bytes; "⦃name : dom⦄" -> 9 UTF-8 bytes
    binder_overhead = 9 if binder_info == "strictImplicit" else 5
    # "(fun <binder> => <body>)" -> 10 bytes; "(∀ <binder>, <body>)" -> 8 UTF-8 bytes
    outer_overhead = 10 if kind == "lam" else 8
    return outer_overhead + binder_overhead + name_bytes


def _render_kernel_expr(
    node: dict[str, Any],
    ctx: list[str],
    fresh: list[int],
    *,
    max_depth: int = DEFAULT_MAX_DAG_DEPTH,
    max_emitted_bytes: int = DEFAULT_MAX_EMITTED_BYTES,
    max_work: int = DEFAULT_MAX_RENDER_WORK,
) -> str:
    """Iteratively render a Lean Expr JSON tree with strict depth, work, and UTF-8 byte caps."""
    if max_depth < 1 or max_emitted_bytes < 0 or max_work < 1:
        raise ValueError("invalid proof expression resource budget")
    if not isinstance(node, dict):
        raise ValueError("malformed proof expression node")

    work_stack: list[tuple[Any, ...]] = [("eval", node, tuple(ctx), 1)]
    results: list[tuple[str, int]] = []
    steps = 0
    active_bytes = 0

    def push_result(text: str, nbytes: int) -> None:
        nonlocal active_bytes
        if active_bytes + nbytes > max_emitted_bytes:
            raise ValueError(f"emitted proof exceeded bounded byte budget ({max_emitted_bytes} bytes)")
        results.append((text, nbytes))
        active_bytes += nbytes

    while work_stack:
        frame = work_stack.pop()
        tag = frame[0]
        steps += 1
        if steps > max_work:
            raise ValueError(f"emitted proof exceeded bounded work budget ({max_work} steps)")

        if tag == "eval":
            cur, cur_ctx, depth = frame[1], frame[2], frame[3]
            if depth > max_depth:
                raise ValueError(f"proof expression exceeded bounded depth ({max_depth})")
            if not isinstance(cur, dict):
                raise ValueError("malformed proof expression node")
            kind = cur.get("k")
            if kind == "bvar":
                index = cur.get("i", -1)
                if type(index) is not int or index < 0 or index >= len(cur_ctx):
                    raise ValueError("proof expression contains an unresolved de Bruijn variable")
                text = cur_ctx[index]
                push_result(text, _utf8_len(text))
            elif kind == "const":
                remaining = max_emitted_bytes - active_bytes
                text = _render_const_node(cur, remaining)
                push_result(text, _utf8_len(text))
            elif kind == "nat":
                remaining = max_emitted_bytes - active_bytes
                text = _render_nat_literal(cur.get("v", 0), remaining)
                push_result(text, len(text))
            elif kind == "str":
                remaining = max_emitted_bytes - active_bytes
                text = _render_str_literal(cur.get("v", ""), remaining)
                push_result(text, _utf8_len(text))
            elif kind == "sort":
                remaining = max_emitted_bytes - active_bytes
                text = _render_sort_node(cur, remaining)
                push_result(text, _utf8_len(text))
            elif kind == "proj":
                index = cur.get("i")
                target = cur.get("e")
                if type(index) is not int or index < 0 or not isinstance(target, dict):
                    raise ValueError("malformed projection in extracted proof expression")
                work_stack.append(("proj", index))
                work_stack.append(("eval", target, cur_ctx, depth + 1))
            elif kind == "app":
                fn_node, args = cur.get("fn"), cur.get("args")
                if not isinstance(fn_node, dict) or not isinstance(args, list):
                    raise ValueError("malformed application in extracted proof expression")
                if len(args) > max_emitted_bytes:
                    raise ValueError(f"emitted proof exceeded bounded byte budget ({max_emitted_bytes} bytes)")
                prefix_at = fn_node.get("k") in ("const", "bvar")
                work_stack.append(("app", len(args), prefix_at))
                for arg in reversed(args):
                    work_stack.append(("eval", arg, cur_ctx, depth + 1))
                work_stack.append(("eval", fn_node, cur_ctx, depth + 1))
            elif kind in ("lam", "forall"):
                raw_name = re.sub(r"[^A-Za-z_0-9]", "_", str(cur.get("n", "x")))
                if not raw_name or not re.match(r"[A-Za-z_]", raw_name):
                    raw_name = "x"
                name = f"morph_{raw_name}_{fresh[0]}"
                fresh[0] += 1
                domain, body = cur.get("dom"), cur.get("body")
                if not isinstance(domain, dict) or not isinstance(body, dict):
                    raise ValueError("malformed binder in extracted proof expression")
                binder_info = str(cur.get("bi", "default"))
                wrapper_b = _binder_wrapper_bytes(kind, _utf8_len(name), binder_info)
                if active_bytes + wrapper_b > max_emitted_bytes:
                    raise ValueError(f"emitted proof exceeded bounded byte budget ({max_emitted_bytes} bytes)")
                work_stack.append(("binder", kind, name, binder_info))
                work_stack.append(("eval", body, (name, *cur_ctx), depth + 1))
                work_stack.append(("eval", domain, cur_ctx, depth + 1))
            elif kind == "let":
                name = f"morph_let_{fresh[0]}"
                fresh[0] += 1
                ty, value, body = cur.get("ty"), cur.get("val"), cur.get("body")
                if not all(isinstance(part, dict) for part in (ty, value, body)):
                    raise ValueError("malformed let in extracted proof expression")
                let_overhead = 15 + len(name)  # "(let " + name + " : " + " := " + "; " + ")"
                if active_bytes + let_overhead > max_emitted_bytes:
                    raise ValueError(f"emitted proof exceeded bounded byte budget ({max_emitted_bytes} bytes)")
                work_stack.append(("let", name))
                work_stack.append(("eval", body, (name, *cur_ctx), depth + 1))
                work_stack.append(("eval", value, cur_ctx, depth + 1))
                work_stack.append(("eval", ty, cur_ctx, depth + 1))
            else:
                raise ValueError(f"unsupported extracted proof expression node `{kind}`")
        elif tag == "proj":
            index = frame[1]
            inner, inner_b = results.pop()
            active_bytes -= inner_b
            suffix = f".{index + 1})"
            total_b = 3 + inner_b + len(suffix)  # "((" + inner + ")" + suffix
            if active_bytes + total_b > max_emitted_bytes:
                raise ValueError(f"emitted proof exceeded bounded byte budget ({max_emitted_bytes} bytes)")
            push_result(f"(({inner}){suffix}", total_b)
        elif tag == "app":
            nargs, prefix_at = frame[1], frame[2]
            arg_items = results[len(results) - nargs:] if nargs else []
            if nargs:
                del results[len(results) - nargs:]
            head, head_b = results.pop()
            args_b = sum(b for _, b in arg_items)
            active_bytes -= head_b + args_b
            total_b = 2 + head_b + (1 if prefix_at else 0) + (args_b + nargs if nargs else 0)
            if active_bytes + total_b > max_emitted_bytes:
                raise ValueError(f"emitted proof exceeded bounded byte budget ({max_emitted_bytes} bytes)")
            if prefix_at:
                head = "@" + head
            if arg_items:
                rendered = f"({head} {' '.join(s for s, _ in arg_items)})"
            else:
                rendered = f"({head})"
            push_result(rendered, total_b)
        elif tag == "binder":
            kind, name, binder_info = frame[1], frame[2], frame[3]
            body_s, body_b = results.pop()
            dom_s, dom_b = results.pop()
            active_bytes -= dom_b + body_b
            total_b = _binder_wrapper_bytes(kind, _utf8_len(name), binder_info) + dom_b + body_b
            if active_bytes + total_b > max_emitted_bytes:
                raise ValueError(f"emitted proof exceeded bounded byte budget ({max_emitted_bytes} bytes)")
            binder = _format_binder(name, dom_s, binder_info)
            rendered = f"(fun {binder} => {body_s})" if kind == "lam" else f"(∀ {binder}, {body_s})"
            push_result(rendered, total_b)
        elif tag == "let":
            name = frame[1]
            body_s, body_b = results.pop()
            val_s, val_b = results.pop()
            ty_s, ty_b = results.pop()
            active_bytes -= ty_b + val_b + body_b
            total_b = 15 + len(name) + ty_b + val_b + body_b
            if active_bytes + total_b > max_emitted_bytes:
                raise ValueError(f"emitted proof exceeded bounded byte budget ({max_emitted_bytes} bytes)")
            push_result(f"(let {name} : {ty_s} := {val_s}; {body_s})", total_b)

    if len(results) != 1:
        raise ValueError("malformed proof expression evaluation state")
    return results[0][0]


def _remap_proof_dag_constants(dag: dict[str, Any], mapping: dict[str, str]) -> dict[str, Any]:
    if not isinstance(dag, dict):
        raise ValueError("malformed proof Expr DAG")
    nodes = dag.get("nodes")
    if not isinstance(nodes, list):
        raise ValueError("malformed proof Expr DAG")
    if len(nodes) > DEFAULT_MAX_DAG_NODES:
        raise ValueError(f"proof Expr DAG exceeded bounded node budget ({DEFAULT_MAX_DAG_NODES} nodes)")
    copied = [dict(node) if isinstance(node, dict) else node for node in nodes]
    for node in copied:
        if isinstance(node, dict) and node.get("k") == "const" and node.get("n") in mapping:
            node["n"] = mapping[node["n"]]
    return {"root": dag.get("root"), "nodes": copied}


def _render_kernel_expr_dag(
    dag: dict[str, Any],
    ctx: list[str],
    fresh: list[int],
    *,
    share_threshold: int = 128,
    minimum_expansion: int = 5_000_000,
    max_emitted_bytes: int = DEFAULT_MAX_EMITTED_BYTES,
    max_nodes: int = DEFAULT_MAX_DAG_NODES,
    max_edges: int = DEFAULT_MAX_DAG_EDGES,
    max_depth: int = DEFAULT_MAX_DAG_DEPTH,
    max_work: int = DEFAULT_MAX_RENDER_WORK,
) -> str:
    """Render a postorder Lean Expr DAG with pre-render saturating resource bounds."""
    if (
        max_emitted_bytes < 0
        or max_nodes < 1
        or max_edges < 0
        or max_depth < 1
        or max_work < 1
        or share_threshold < 0
        or minimum_expansion < 0
    ):
        raise ValueError("invalid proof Expr DAG resource budget")
    if not isinstance(dag, dict):
        raise ValueError("malformed proof Expr DAG root or node table")
    nodes = dag.get("nodes")
    root = dag.get("root")
    if not isinstance(nodes, list) or type(root) is not int or not (0 <= root < len(nodes)):
        raise ValueError("malformed proof Expr DAG root or node table")
    if len(nodes) > max_nodes:
        raise ValueError(f"proof Expr DAG exceeded bounded node budget ({max_nodes} nodes)")
    if not isinstance(ctx, list) or any(not isinstance(item, str) for item in ctx):
        raise ValueError("malformed proof Expr DAG context")

    num_nodes = len(nodes)
    sizes: list[int] = [0] * num_nodes
    depths: list[int] = [0] * num_nodes
    free_bvars: list[frozenset[int]] = [frozenset()] * num_nodes
    incoming = [0] * num_nodes
    node_refs: list[tuple[int, ...]] = [()] * num_nodes
    total_edges = 0

    # Phase 1: Single-pass O(V + E) iterative validation, postorder acyclicity,
    # depth limit, edge budget, tree size, and free de Bruijn variable sets.
    for index, node in enumerate(nodes):
        if not isinstance(node, dict):
            raise ValueError("proof Expr DAG is truncated or malformed (malformed)")
        kind = node.get("k")
        if kind in {"depth_limit", "node_limit"}:
            raise ValueError(f"proof Expr DAG is truncated or malformed ({kind})")

        if kind == "bvar":
            bvar_i = node.get("i")
            if type(bvar_i) is not int:
                raise ValueError("proof DAG contains an unresolved de Bruijn variable")
            refs: list[int] = []
        elif kind in {"const", "nat", "str", "sort", "fvar", "mvar"}:
            refs = []
        elif kind == "proj":
            position, target = node.get("i"), node.get("e")
            if type(position) is not int or position < 0 or type(target) is not int:
                raise ValueError("malformed projection in proof DAG")
            refs = [target]
        elif kind == "app":
            fn_id, args = node.get("fn"), node.get("args")
            if type(fn_id) is not int or not isinstance(args, list):
                raise ValueError("malformed DAG application")
            if any(type(arg) is not int for arg in args):
                raise ValueError("proof Expr DAG has a forward or invalid reference")
            refs = [fn_id, *args]
        elif kind in {"lam", "forall"}:
            dom_id, body_id = node.get("dom"), node.get("body")
            if type(dom_id) is not int or type(body_id) is not int:
                raise ValueError("malformed binder in proof DAG")
            refs = [dom_id, body_id]
        elif kind == "let":
            ty_id, val_id, body_id = node.get("ty"), node.get("val"), node.get("body")
            if type(ty_id) is not int or type(val_id) is not int or type(body_id) is not int:
                raise ValueError("malformed let in proof DAG")
            refs = [ty_id, val_id, body_id]
        else:
            raise ValueError(f"unsupported proof expression DAG node `{kind}`")

        total_edges += len(refs)
        if total_edges > max_edges:
            raise ValueError(f"proof Expr DAG exceeded bounded edge budget ({max_edges} edges)")

        max_child_depth = 0
        size_acc = 1
        for ref in refs:
            if ref < 0 or ref >= index:
                raise ValueError("proof Expr DAG has a forward or invalid reference")
            incoming[ref] += 1
            if depths[ref] > max_child_depth:
                max_child_depth = depths[ref]
            size_acc += sizes[ref]
            if size_acc > 1_000_000_000:
                size_acc = 1_000_000_000

        depth = max_child_depth + 1
        if depth > max_depth:
            raise ValueError(f"proof Expr DAG exceeded bounded depth ({max_depth})")
        depths[index] = depth
        sizes[index] = size_acc
        node_refs[index] = tuple(refs)

        if kind == "bvar":
            free_bvars[index] = frozenset({node["i"]})
        elif kind in {"fvar", "mvar"}:
            free_bvars[index] = frozenset({-1})
        elif kind in {"lam", "forall"}:
            domain_free = free_bvars[node["dom"]]
            body_free = free_bvars[node["body"]]
            free_bvars[index] = domain_free | frozenset(i - 1 for i in body_free if i > 0)
        elif kind == "let":
            body_free = free_bvars[node["body"]]
            free_bvars[index] = (
                free_bvars[node["ty"]]
                | free_bvars[node["val"]]
                | frozenset(i - 1 for i in body_free if i > 0)
            )
        elif refs:
            free_bvars[index] = frozenset().union(*(free_bvars[r] for r in refs))

    # Closed repeated nodes can be bound once around the whole expression.
    # Open nodes are deliberately excluded: the same de Bruijn index under
    # different binders can denote different variables.
    effective_share_threshold = share_threshold if sizes[root] >= minimum_expansion else 1_000_000_000
    globally_shared = {
        i for i, node in enumerate(nodes)
        if incoming[i] > 1 and not free_bvars[i] and node.get("k") not in {"const", "nat", "str", "sort"}
        and sizes[i] >= effective_share_threshold
    }
    sorted_global = sorted(globally_shared)

    # Identify nodes reachable from root (and globally shared roots) in O(V + E)
    # so leaf pre-rendering and saturating byte bounds only touch live nodes.
    reachable = [False] * num_nodes
    reach_stack = [root, *sorted_global]
    while reach_stack:
        cur = reach_stack.pop()
        if reachable[cur]:
            continue
        reachable[cur] = True
        reach_stack.extend(node_refs[cur])

    # Phase 2: O(V + E) pre-render saturating lower-bound estimator.
    # Rejects oversized expansions BEFORE any large intermediate string allocation
    # while guaranteeing zero false rejections of valid in-budget DAGs.
    sat_cap = max_emitted_bytes + 1
    ctx_byte_lens = [_utf8_len(item) for item in ctx]
    # Any DAG-introduced binder is "morph_{raw}_{n}" (>= 8 bytes) or "morph_let_{n}" (>= 11 bytes).
    min_bvar_bytes = min([8, *ctx_byte_lens])
    min_shared_ref_bytes = 14  # len("morph_shared_0")
    min_node_bytes = [0] * num_nodes
    leaf_cache: dict[int, tuple[str, int]] = {}

    def sat_add(a: int, b: int) -> int:
        s = a + b
        return sat_cap if s >= sat_cap else s

    def ref_min_bytes(ref: int) -> int:
        if ref in globally_shared:
            return min_shared_ref_bytes
        return min_node_bytes[ref]

    for index in range(num_nodes):
        if not reachable[index]:
            continue
        node = nodes[index]
        kind = node["k"]
        if kind == "bvar":
            min_node_bytes[index] = min(sat_cap, min_bvar_bytes)
        elif kind == "const":
            rendered = _render_const_node(node, max_emitted_bytes)
            nbytes = _utf8_len(rendered)
            leaf_cache[index] = (rendered, nbytes)
            min_node_bytes[index] = min(sat_cap, nbytes)
        elif kind == "nat":
            rendered = _render_nat_literal(node.get("v", 0), max_emitted_bytes)
            nbytes = len(rendered)
            leaf_cache[index] = (rendered, nbytes)
            min_node_bytes[index] = min(sat_cap, nbytes)
        elif kind == "str":
            rendered = _render_str_literal(node.get("v", ""), max_emitted_bytes)
            nbytes = _utf8_len(rendered)
            leaf_cache[index] = (rendered, nbytes)
            min_node_bytes[index] = min(sat_cap, nbytes)
        elif kind == "sort":
            rendered = _render_sort_node(node, max_emitted_bytes)
            nbytes = _utf8_len(rendered)
            leaf_cache[index] = (rendered, nbytes)
            min_node_bytes[index] = min(sat_cap, nbytes)
        elif kind in {"fvar", "mvar"}:
            min_node_bytes[index] = 1
        elif kind == "proj":
            suffix_b = 5 + len(str(node["i"] + 1))  # "((" + ")." + digits + ")"
            min_node_bytes[index] = sat_add(suffix_b, ref_min_bytes(node["e"]))
        elif kind == "app":
            fn_id = node["fn"]
            args = node["args"]
            at_b = 1 if nodes[fn_id].get("k") in ("const", "bvar") else 0
            can_local_share = (
                effective_share_threshold < 1_000_000_000
                and len(args) >= 2
                and sizes[index] >= effective_share_threshold
            )
            acc = sat_add(2 + at_b, min(ref_min_bytes(fn_id), min_shared_ref_bytes) if can_local_share else ref_min_bytes(fn_id))
            for arg in args:
                arg_b = min(ref_min_bytes(arg), min_shared_ref_bytes) if can_local_share else ref_min_bytes(arg)
                acc = sat_add(acc, sat_add(1, arg_b))
                if acc >= sat_cap:
                    break
            min_node_bytes[index] = acc
        elif kind in {"lam", "forall"}:
            raw = re.sub(r"[^A-Za-z_0-9]", "_", str(node.get("n", "x")))
            min_name_b = 8 + len(raw)  # "morph_" + raw + "_" + >=1 digit
            wrapper_b = _binder_wrapper_bytes(kind, min_name_b, node.get("bi", "default"))
            min_node_bytes[index] = sat_add(
                wrapper_b,
                sat_add(ref_min_bytes(node["dom"]), ref_min_bytes(node["body"])),
            )
        elif kind == "let":
            # "(let morph_let_0 : <ty> := <val>; <body>)" -> 26 bytes overhead
            acc = sat_add(26, ref_min_bytes(node["ty"]))
            acc = sat_add(acc, ref_min_bytes(node["val"]))
            acc = sat_add(acc, ref_min_bytes(node["body"]))
            min_node_bytes[index] = acc

    total_min_bytes = ref_min_bytes(root)
    for g_idx in sorted_global:
        # "(let morph_shared_0 := <val>; <body>)" -> 26 bytes overhead + val
        total_min_bytes = sat_add(total_min_bytes, sat_add(26, min_node_bytes[g_idx]))
        if total_min_bytes > max_emitted_bytes:
            break
    if total_min_bytes > max_emitted_bytes:
        raise ValueError(f"emitted proof exceeded bounded byte budget ({max_emitted_bytes} bytes)")

    # Phase 3: Iterative bounded rendering with memoized visible_nodes and live byte/work caps.
    visible_cache: dict[int, frozenset[int]] = {}
    work_steps = 0

    def bump_work(amount: int = 1) -> None:
        nonlocal work_steps
        work_steps += amount
        if work_steps > max_work:
            raise ValueError(f"emitted proof exceeded bounded work budget ({max_work} steps)")

    def visible_nodes(start: int) -> frozenset[int]:
        cached = visible_cache.get(start)
        if cached is not None:
            return cached
        seen: set[int] = set()
        stack = [start]
        while stack:
            current = stack.pop()
            if current in seen:
                continue
            bump_work()
            seen.add(current)
            item = nodes[current]
            item_k = item["k"]
            # Do not cross a binder body: its bvars belong to a
            # different scope and are considered by its own apps.
            if item_k == "app":
                stack.append(item["fn"])
                stack.extend(item["args"])
            elif item_k == "proj":
                stack.append(item["e"])
            elif item_k == "let":
                stack.append(item["ty"])
                stack.append(item["val"])
            elif item_k in {"lam", "forall"}:
                stack.append(item["dom"])
        frozen = frozenset(seen)
        visible_cache[start] = frozen
        return frozen

    global_names: dict[int, str] = {}
    shared_defs: list[tuple[str, str, int]] = []
    for index in sorted_global:
        name = f"morph_shared_{fresh[0]}"
        fresh[0] += 1
        global_names[index] = name
        shared_defs.append((name, "", 0))

    shared_defs_bytes = 0

    def render_iterative(root_index: int, init_ctx: list[str], reserved_bytes: int) -> tuple[str, int]:
        work_stack: list[tuple[Any, ...]] = [("eval", root_index, tuple(init_ctx), {})]
        results: list[tuple[str, int]] = []
        active_bytes = reserved_bytes

        def push_result(text: str, nbytes: int) -> None:
            nonlocal active_bytes
            if active_bytes + nbytes > max_emitted_bytes:
                raise ValueError(f"emitted proof exceeded bounded byte budget ({max_emitted_bytes} bytes)")
            results.append((text, nbytes))
            active_bytes += nbytes

        while work_stack:
            frame = work_stack.pop()
            tag = frame[0]
            bump_work()

            if tag == "eval":
                index, local_ctx, local_shared = frame[1], frame[2], frame[3]
                if index in local_shared:
                    text = local_shared[index]
                    push_result(text, len(text))
                    continue
                if index in global_names:
                    text = global_names[index]
                    push_result(text, len(text))
                    continue
                node = nodes[index]
                kind = node["k"]
                if kind == "bvar":
                    i = node["i"]
                    if i < 0 or i >= len(local_ctx):
                        raise ValueError("proof DAG contains an unresolved de Bruijn variable")
                    text = local_ctx[i]
                    push_result(text, _utf8_len(text))
                elif kind in {"const", "nat", "str", "sort"}:
                    cached_leaf = leaf_cache.get(index)
                    if cached_leaf is None:
                        raise ValueError(f"missing pre-rendered leaf at DAG node {index}")
                    push_result(cached_leaf[0], cached_leaf[1])
                elif kind in {"fvar", "mvar"}:
                    raise ValueError(f"unsupported extracted proof expression node `{kind}`")
                elif kind == "proj":
                    work_stack.append(("proj", node["i"]))
                    work_stack.append(("eval", node["e"], local_ctx, local_shared))
                elif kind == "app":
                    fn_id = node["fn"]
                    args = node["args"]
                    candidates: list[int] = []
                    if (
                        effective_share_threshold < 1_000_000_000
                        and len(args) >= 2
                        and sizes[index] >= effective_share_threshold
                    ):
                        occurrences: dict[int, int] = {}
                        for arg in args:
                            for candidate in visible_nodes(arg):
                                occurrences[candidate] = occurrences.get(candidate, 0) + 1
                        eligible = sorted(
                            (
                                candidate for candidate, count in occurrences.items()
                                if count > 1
                                and sizes[candidate] >= effective_share_threshold
                                and nodes[candidate]["k"] not in {"const", "nat", "str", "sort", "bvar"}
                                and all(0 <= bvar < len(local_ctx) for bvar in free_bvars[candidate])
                            ),
                            key=lambda candidate: (-sizes[candidate], candidate),
                        )
                        covered: set[int] = set()
                        for candidate in eligible:
                            if candidate not in covered:
                                candidates.append(candidate)
                                covered.update(visible_nodes(candidate))

                    if candidates:
                        scoped = dict(local_shared)
                        cand_names: list[str] = []
                        for candidate in candidates:
                            name = f"morph_shared_{fresh[0]}"
                            fresh[0] += 1
                            scoped[candidate] = name
                            cand_names.append(name)
                    else:
                        scoped = local_shared
                        cand_names = []

                    prefix_at = nodes[fn_id]["k"] in ("const", "bvar")
                    # Preserve exact evaluation/fresh-counter order:
                    # 1. candidates (with local_shared), 2. args (with scoped), 3. fn_id (with scoped)
                    work_stack.append(("app", cand_names, len(args), prefix_at))
                    work_stack.append(("eval", fn_id, local_ctx, scoped))
                    for arg in reversed(args):
                        work_stack.append(("eval", arg, local_ctx, scoped))
                    for candidate in reversed(candidates):
                        work_stack.append(("eval", candidate, local_ctx, local_shared))
                elif kind in {"lam", "forall"}:
                    raw = re.sub(r"[^A-Za-z_0-9]", "_", str(node.get("n", "x")))
                    name = f"morph_{raw}_{fresh[0]}"
                    fresh[0] += 1
                    bi = node.get("bi", "default")
                    wrapper_b = _binder_wrapper_bytes(kind, len(name), bi)
                    if active_bytes + wrapper_b > max_emitted_bytes:
                        raise ValueError(f"emitted proof exceeded bounded byte budget ({max_emitted_bytes} bytes)")
                    binder_shared = (
                        {shared: value for shared, value in local_shared.items() if not free_bvars[shared]}
                        if local_shared
                        else {}
                    )
                    work_stack.append(("binder", kind, name, bi))
                    work_stack.append(("eval", node["body"], (name, *local_ctx), binder_shared))
                    work_stack.append(("eval", node["dom"], local_ctx, {}))
                elif kind == "let":
                    name = f"morph_let_{fresh[0]}"
                    fresh[0] += 1
                    let_overhead = 15 + len(name)
                    if active_bytes + let_overhead > max_emitted_bytes:
                        raise ValueError(f"emitted proof exceeded bounded byte budget ({max_emitted_bytes} bytes)")
                    binder_shared = (
                        {shared: value for shared, value in local_shared.items() if not free_bvars[shared]}
                        if local_shared
                        else {}
                    )
                    work_stack.append(("let", name))
                    work_stack.append(("eval", node["body"], (name, *local_ctx), binder_shared))
                    work_stack.append(("eval", node["val"], local_ctx, local_shared))
                    work_stack.append(("eval", node["ty"], local_ctx, local_shared))
            elif tag == "proj":
                position = frame[1]
                inner, inner_b = results.pop()
                active_bytes -= inner_b
                suffix = f".{position + 1})"
                total_b = 3 + inner_b + len(suffix)
                if active_bytes + total_b > max_emitted_bytes:
                    raise ValueError(f"emitted proof exceeded bounded byte budget ({max_emitted_bytes} bytes)")
                push_result(f"(({inner}){suffix}", total_b)
            elif tag == "app":
                cand_names, nargs, prefix_at = frame[1], frame[2], frame[3]
                ncands = len(cand_names)
                fn_s, fn_b = results.pop()
                arg_items = results[len(results) - nargs:] if nargs else []
                if nargs:
                    del results[len(results) - nargs:]
                cand_items = results[len(results) - ncands:] if ncands else []
                if ncands:
                    del results[len(results) - ncands:]
                args_b = sum(b for _, b in arg_items)
                cands_b = sum(b for _, b in cand_items)
                active_bytes -= fn_b + args_b + cands_b
                body_b = 2 + fn_b + (1 if prefix_at else 0) + (args_b + nargs if nargs else 0)
                let_wrappers_b = sum(12 + len(cname) for cname in cand_names) + cands_b  # "(let " + name + " := " + val + "; " + ")"
                total_b = body_b + let_wrappers_b
                if active_bytes + total_b > max_emitted_bytes:
                    raise ValueError(f"emitted proof exceeded bounded byte budget ({max_emitted_bytes} bytes)")
                if prefix_at:
                    fn_s = "@" + fn_s
                body = f"({fn_s} {' '.join(s for s, _ in arg_items)})" if arg_items else f"({fn_s})"
                for cname, (cval, _) in reversed(list(zip(cand_names, cand_items))):
                    body = f"(let {cname} := {cval}; {body})"
                push_result(body, total_b)
            elif tag == "binder":
                kind, name, bi = frame[1], frame[2], frame[3]
                body_s, body_b = results.pop()
                dom_s, dom_b = results.pop()
                active_bytes -= dom_b + body_b
                total_b = _binder_wrapper_bytes(kind, len(name), bi) + dom_b + body_b
                if active_bytes + total_b > max_emitted_bytes:
                    raise ValueError(f"emitted proof exceeded bounded byte budget ({max_emitted_bytes} bytes)")
                binder = _format_binder(name, dom_s, bi)
                rendered = f"(fun {binder} => {body_s})" if kind == "lam" else f"(∀ {binder}, {body_s})"
                push_result(rendered, total_b)
            elif tag == "let":
                name = frame[1]
                body_s, body_b = results.pop()
                val_s, val_b = results.pop()
                ty_s, ty_b = results.pop()
                active_bytes -= ty_b + val_b + body_b
                total_b = 15 + len(name) + ty_b + val_b + body_b
                if active_bytes + total_b > max_emitted_bytes:
                    raise ValueError(f"emitted proof exceeded bounded byte budget ({max_emitted_bytes} bytes)")
                push_result(f"(let {name} : {ty_s} := {val_s}; {body_s})", total_b)

        if len(results) != 1:
            raise ValueError("malformed proof Expr DAG evaluation state")
        return results[0]

    for pos, index in enumerate(sorted_global):
        name = global_names[index]
        # Temporarily render the definition itself, while references to other
        # selected nodes remain names. Topological order guarantees they exist.
        global_names.pop(index)
        wrapper_overhead = 12 + len(name)  # "(let " + name + " := " + "; " + ")"
        value, val_b = render_iterative(index, ctx, shared_defs_bytes + wrapper_overhead)
        global_names[index] = name
        shared_defs[pos] = (name, value, val_b)
        shared_defs_bytes += wrapper_overhead + val_b
        if shared_defs_bytes > max_emitted_bytes:
            raise ValueError(f"emitted proof exceeded bounded byte budget ({max_emitted_bytes} bytes)")

    body, body_b = render_iterative(root, ctx, shared_defs_bytes)
    total_final_bytes = body_b + shared_defs_bytes
    if total_final_bytes > max_emitted_bytes:
        raise ValueError(f"emitted proof exceeded bounded byte budget ({max_emitted_bytes} bytes)")
    for name, value, _ in reversed(shared_defs):
        body = f"(let {name} := {value}; {body})"
    if _utf8_len(body) > max_emitted_bytes:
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
    max_emitted_bytes: int = DEFAULT_MAX_EMITTED_BYTES,
    max_bundle_bytes: int = DEFAULT_MAX_BUNDLE_BYTES,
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
        if max_emitted_bytes < 0 or max_bundle_bytes < 0:
            raise ValueError("invalid certificate bundle byte budget")
        bundle_bytes = 0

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
            remaining_bundle = max_bundle_bytes - bundle_bytes
            if remaining_bundle < 0:
                raise ValueError(f"replay bundle exceeded bounded byte budget ({max_bundle_bytes} bytes)")
            item_budget = min(max_emitted_bytes, remaining_bundle)
            proof_term = (
                _render_kernel_expr_dag(proof_expr, [], [0], max_emitted_bytes=item_budget)
                if extracted.value_expr_dag is not None
                else _render_kernel_expr(proof_expr, [], [0], max_emitted_bytes=item_budget)
            )
            exact_type = _render_kernel_expr(extracted.type_expr, [], [0], max_emitted_bytes=item_budget)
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
            part_bytes = _utf8_len(replay_source) + _utf8_len(emitted_source)
            if bundle_bytes + part_bytes > max_bundle_bytes:
                raise ValueError(f"replay bundle exceeded bounded byte budget ({max_bundle_bytes} bytes)")
            bundle_bytes += part_bytes
            module_parts.extend((replay_source, emitted_source))
            output_hashes[name] = ir.canonical_statement_hash()

        header = "\n".join(f"import {item}" for item in sorted(imports))
        # Exact replay of large elaborated Expr DAGs can exceed Lean's default
        # heartbeat budget while checking the proof term. This only removes the
        # resource cap for this isolated verification compilation; it changes
        # no kernel rules, assumptions, or certificate predicates.
        chunks: list[str] = [header + "\n\nset_option maxHeartbeats 0\n\nnamespace MorphCertificate\n"]
        total_code_bytes = _utf8_len(chunks[0])
        for part in module_parts:
            if part.startswith("theorem replay_"):
                chunk = part + "\n"
            else:
                chunk = "end MorphCertificate\n\n" + part + "\n\nnamespace MorphCertificate\n"
            total_code_bytes += _utf8_len(chunk)
            if total_code_bytes > max_bundle_bytes:
                raise ValueError(f"replay bundle exceeded bounded byte budget ({max_bundle_bytes} bytes)")
            chunks.append(chunk)
        footer = "end MorphCertificate\n"
        if total_code_bytes + len(footer) > max_bundle_bytes:
            raise ValueError(f"replay bundle exceeded bounded byte budget ({max_bundle_bytes} bytes)")
        chunks.append(footer)
        code = "".join(chunks)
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
