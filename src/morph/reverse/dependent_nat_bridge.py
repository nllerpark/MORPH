"""Fail-closed bridge for a tiny serialized Nat / dependent Fin fragment.

This handles local references, Nat literals, `Nat.succ`, `Nat.add`, Nat-domain
lambdas/applications, and the exact Fin-zero lambda body constructor documented
below. Stable IDs are resolved against a checked scope and represented by de
Bruijn indices. It does not type-check arbitrary Lean expressions or certify
theorem statements.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import subprocess
import time
from typing import Any, Sequence

from ..ast_nodes import LeanExprSyntaxNode


WIRE_THEOREM_BASIS = "Morph.DependentCore.Serialized.Wire.certificate_source_semantics"


@dataclass(frozen=True)
class SerializedWireReceipt:
    """Result of checking a canonical wire payload with Lean's `MorphSerializedWire`."""

    applicable: bool
    accepted: bool
    wire_sha256: str
    wire_bytes: int
    lean_exit_code: int
    elapsed_s: float
    theorem_basis: str = WIRE_THEOREM_BASIS
    reason: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "applicable": self.applicable,
            "accepted": self.accepted,
            "wire_sha256": self.wire_sha256,
            "wire_bytes": self.wire_bytes,
            "lean_exit_code": self.lean_exit_code,
            "elapsed_s": round(self.elapsed_s, 4),
            "theorem_basis": self.theorem_basis,
            "reason": self.reason,
        }


def extract_closed_syntax_node(expr_dict: dict[str, Any]) -> LeanExprSyntaxNode | None:
    """Convert an extracted Lean `Expr` dict into a closed `LeanExprSyntaxNode`."""
    from .expression_decoder import LeanExprDecoder

    if not isinstance(expr_dict, dict):
        return None
    return LeanExprDecoder()._decode_lean_syntax(expr_dict, [])


def certify_raw_wire_json_in_lean(
    wire_json: str,
    repo_root: Path,
    *,
    timeout: int = 45,
) -> SerializedWireReceipt:
    """Invoke Lean's `MorphSerializedWire.certifyClosedWireWithBinding` on raw wire JSON.

    Fails closed on any non-zero Lean exit, timeout, or non-`true` checker output.
    """
    started = time.perf_counter()
    raw_bytes = wire_json.encode("utf-8")
    digest = hashlib.sha256(raw_bytes).hexdigest()
    lean_script = (
        "import MorphSerializedWire\n"
        "open Morph.DependentCore.Serialized.Wire\n"
        f"#eval (certifyClosedWireWithBinding {json.dumps(wire_json)}).isOk\n"
    )
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            cwd=str(Path(repo_root).resolve()),
            input=lean_script,
            text=True,
            capture_output=True,
            timeout=timeout,
            check=False,
        )
    except (subprocess.TimeoutExpired, OSError) as exc:
        return SerializedWireReceipt(
            applicable=True,
            accepted=False,
            wire_sha256=digest,
            wire_bytes=len(raw_bytes),
            lean_exit_code=-1,
            elapsed_s=time.perf_counter() - started,
            reason=f"lean_wire_check_error:{type(exc).__name__}",
        )
    elapsed = time.perf_counter() - started
    lines = [line.strip() for line in (proc.stdout + "\n" + proc.stderr).splitlines() if line.strip()]
    accepted = proc.returncode == 0 and any(line == "true" for line in lines) and not any(line == "false" for line in lines)
    reason = "accepted" if accepted else ("wire_rejected_by_lean_checker" if proc.returncode == 0 else "lean_checker_nonzero_exit")
    return SerializedWireReceipt(
        applicable=True,
        accepted=accepted,
        wire_sha256=digest,
        wire_bytes=len(raw_bytes),
        lean_exit_code=proc.returncode,
        elapsed_s=elapsed,
        reason=reason,
    )


def certify_serialized_wire_in_lean(
    node: LeanExprSyntaxNode,
    repo_root: Path,
    *,
    timeout: int = 45,
) -> SerializedWireReceipt:
    """Certify a `LeanExprSyntaxNode` in the closed Nat/Fin/Pi fragment via Lean."""
    started = time.perf_counter()
    try:
        decode_nat_expr(node, ())
        wire_json = canonical_wire_json(node)
    except ValueError as exc:
        return SerializedWireReceipt(
            applicable=False,
            accepted=False,
            wire_sha256="",
            wire_bytes=0,
            lean_exit_code=0,
            elapsed_s=time.perf_counter() - started,
            reason=str(exc),
        )
    return certify_raw_wire_json_in_lean(wire_json, repo_root, timeout=timeout)


def canonical_wire_json(node: LeanExprSyntaxNode) -> str:
    """Return the exact compact JSON wire form consumed by the Lean checker.

    This is a transport encoding only. Lean parses and checks these bytes
    independently; this helper does not issue a semantic certificate.
    """
    node.validate_shape()
    return json.dumps(node.to_dict(), sort_keys=True, separators=(",", ":"), ensure_ascii=False)


@dataclass(frozen=True)
class NatTerm:
    op: str
    value: int = 0
    index: int = 0
    binder_id: str = ""
    children: tuple[NatTerm, ...] = ()

    def evaluate(self, environment: Sequence[int]):
        if self.op == "literal":
            return self.value
        if self.op == "variable":
            if self.index >= len(environment):
                raise ValueError("de Bruijn index is outside the environment")
            return environment[self.index]
        if self.op == "successor":
            return self.children[0].evaluate(environment) + 1
        if self.op == "finZero":
            if self.children[0].evaluate(environment) <= 0:
                raise ValueError("Fin zero witness requires a positive bound")
            return 0
        if self.op == "add":
            return self.children[0].evaluate(environment) + self.children[1].evaluate(environment)
        if self.op == "lambda":
            body = self.children[0]
            return lambda value: body.evaluate((value, *environment))
        if self.op == "apply":
            function, argument = self.children
            return function.evaluate(environment)(argument.evaluate(environment))
        raise ValueError(f"unsupported checked Nat operation `{self.op}`")

    def render_lean(self, outer_to_inner_ids: Sequence[str], names: dict[str, str] | None = None) -> str:
        if self.op == "literal":
            return str(self.value)
        if self.op == "variable":
            identity = outer_to_inner_ids[-1 - self.index]
            name = (names or {}).get(identity, identity)
            if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9']*", name):
                raise ValueError("stable local has no safe Lean emitted name")
            return name
        if self.op == "successor":
            return f"Nat.succ ({self.children[0].render_lean(outer_to_inner_ids, names)})"
        if self.op == "finZero":
            bound = self.children[0].render_lean(outer_to_inner_ids, names)
            return f"⟨0, Nat.succ_pos ({bound})⟩"
        if self.op == "add":
            left, right = (child.render_lean(outer_to_inner_ids, names) for child in self.children)
            return f"Nat.add ({left}) ({right})"
        if self.op == "lambda":
            name = (names or {}).get(self.binder_id, self.binder_id)
            if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9']*", name):
                raise ValueError("lambda binder has no safe Lean emitted name")
            body = self.children[0].render_lean(
                (*outer_to_inner_ids, self.binder_id), names
            )
            return f"(fun ({name} : Nat) => {body})"
        if self.op == "apply":
            function, argument = self.children
            return (
                f"({function.render_lean(outer_to_inner_ids, names)}) "
                f"({argument.render_lean(outer_to_inner_ids, names)})"
            )
        raise ValueError(f"unsupported checked Nat operation `{self.op}`")


def _stable_index_map(outer_to_inner_ids: Sequence[str]) -> dict[str, int]:
    if any(not isinstance(identity, str) or not identity for identity in outer_to_inner_ids):
        raise ValueError("stable binder identities must be non-empty strings")
    if len(set(outer_to_inner_ids)) != len(outer_to_inner_ids):
        raise ValueError("stable binder scope contains shadowed identities")
    return {identity: len(outer_to_inner_ids) - 1 - position
            for position, identity in enumerate(outer_to_inner_ids)}


def _flatten_app(node: LeanExprSyntaxNode) -> tuple[LeanExprSyntaxNode, tuple[LeanExprSyntaxNode, ...]]:
    chunks: list[tuple[LeanExprSyntaxNode, ...]] = []
    current = node
    while current.kind == "app":
        if len(current.children) < 2:
            raise ValueError("malformed serialized application")
        chunks.append(current.children[1:])
        current = current.children[0]
    return current, tuple(argument for chunk in reversed(chunks) for argument in chunk)


def _decode_ofnat_nat_literal(node: LeanExprSyntaxNode) -> int | None:
    """Decode Lean-elaborated `OfNat.ofNat.{0} Nat k (instOfNatNat k)` with exact metadata."""
    head, arguments = _flatten_app(node)
    if head.kind != "const" or head.name != "OfNat.ofNat" or head.levels != ("0",):
        return None
    if head.local_id or head.value:
        return None
    if len(arguments) != 3 or arguments[0].kind != "const" or arguments[0].name != "Nat" or arguments[0].levels:
        return None
    if arguments[1].kind != "nat":
        return None
    val = arguments[1].value
    inst_head, inst_args = _flatten_app(arguments[2])
    if (
        inst_head.kind == "const" and inst_head.name == "instOfNatNat"
        and not inst_head.levels and not inst_head.local_id and not inst_head.value
        and len(inst_args) == 1
        and inst_args[0].kind == "nat" and inst_args[0].value == val
    ):
        return val
    return None


def _is_nat_zero_literal(node: LeanExprSyntaxNode) -> bool:
    return _decode_ofnat_nat_literal(node) == 0


def _is_nat_hadd_instance(node: LeanExprSyntaxNode) -> bool:
    head, arguments = _flatten_app(node)
    if (
        head.kind != "const" or head.name != "instHAdd" or head.levels != ("0",)
        or head.local_id or head.value or len(arguments) != 2
    ):
        return False
    return (
        arguments[0].kind == "const" and arguments[0].name == "Nat" and not arguments[0].levels
        and arguments[1].kind == "const" and arguments[1].name == "instAddNat" and not arguments[1].levels
    )


def decode_nat_expr(node: LeanExprSyntaxNode, outer_to_inner_ids: Sequence[str]) -> NatTerm:
    """Decode one serialized Expr node, rejecting all syntax outside the fragment."""
    node.validate_shape()
    index_map = _stable_index_map(outer_to_inner_ids)

    def go(current: LeanExprSyntaxNode, scope_ids: Sequence[str], *,
           allow_fin_result: bool = False) -> NatTerm:
        if current.kind == "local":
            scoped_indices = _stable_index_map(scope_ids)
            if current.local_id not in scoped_indices:
                raise ValueError("Nat syntax references a local outside its checked scope")
            return NatTerm("variable", index=scoped_indices[current.local_id])
        if current.kind == "nat":
            return NatTerm("literal", value=current.value)
        if current.kind == "lam":
            if len(current.children) != 2 or current.binder_info != "default":
                raise ValueError("unsupported lambda binder shape or information")
            domain, body = current.children
            if domain.kind != "const" or domain.name != "Nat" or domain.levels:
                raise ValueError("dependent Nat fragment only accepts Nat lambda domains")
            if current.name in scope_ids:
                raise ValueError("lambda binder shadows a stable local identity")
            _stable_index_map((*scope_ids, current.name))
            return NatTerm(
                "lambda", binder_id=current.name,
                children=(go(body, (*scope_ids, current.name), allow_fin_result=True),),
            )
        if current.kind == "app":
            ofnat_val = _decode_ofnat_nat_literal(current)
            if ofnat_val is not None:
                return NatTerm("literal", value=ofnat_val)
            head, arguments = _flatten_app(current)
            if head.kind == "const" and head.name == "Fin.mk":
                if not allow_fin_result:
                    raise ValueError("Fin-zero constructor is supported only as a lambda result")
                if head.levels or len(arguments) != 3:
                    raise ValueError("unsupported Fin constructor evidence")
                bound_head, bound_args = _flatten_app(arguments[0])
                proof_head, proof_args = _flatten_app(arguments[2])
                if (
                    bound_head.kind != "const" or bound_head.name != "Nat.succ"
                    or bound_head.levels or len(bound_args) != 1
                    or proof_head.kind != "const" or proof_head.name != "Nat.succ_pos"
                    or proof_head.levels or len(proof_args) != 1
                    or proof_args[0] != bound_args[0]
                    or not _is_nat_zero_literal(arguments[1])
                ):
                    raise ValueError("Fin zero value or positivity evidence does not match its bound")
                return NatTerm("finZero", children=(go(bound_args[0], scope_ids),))
            if head.kind == "const" and head.name == "HAdd.hAdd":
                if head.levels != ("0", "0", "0") or head.local_id or head.value or len(arguments) != 6:
                    raise ValueError("Nat HAdd has unexpected universe or arity metadata")
                if not (
                    arguments[0].kind == "const" and arguments[0].name == "Nat" and not arguments[0].levels
                    and arguments[1].kind == "const" and arguments[1].name == "Nat" and not arguments[1].levels
                    and arguments[2].kind == "const" and arguments[2].name == "Nat" and not arguments[2].levels
                    and _is_nat_hadd_instance(arguments[3])
                ):
                    raise ValueError("Nat HAdd type or instance dictionary metadata mismatch")
                return NatTerm("add", children=(go(arguments[4], scope_ids), go(arguments[5], scope_ids)))
            if head.kind != "const":
                if head.kind not in ("lam", "app") or len(arguments) != 1:
                    raise ValueError("Nat lambda application must have exactly one argument")
                function, argument = go(head, scope_ids), go(arguments[0], scope_ids)
                if function.op != "lambda":
                    raise ValueError("only checked Nat lambda applications are supported")
                return NatTerm("apply", children=(function, argument))
            if head.levels or head.local_id or head.value:
                raise ValueError("Nat operation has unexpected universe or identity metadata")
            if head.name == "Nat.succ" and len(arguments) == 1:
                return NatTerm("successor", children=(go(arguments[0], scope_ids),))
            if head.name == "Nat.add" and len(arguments) == 2:
                return NatTerm("add", children=(go(arguments[0], scope_ids), go(arguments[1], scope_ids)))
            raise ValueError("unsupported Nat constant or application arity")
        raise ValueError("unsupported syntax in checked Nat fragment")

    return go(node, outer_to_inner_ids)
