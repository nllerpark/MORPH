"""Production checked forward translation boundary backed by `MorphForwardWire.lean`.

For inputs in MORPH's certified executable forward fragment (`Int`/`Prop`
theorems across Python, TeX, and experimental Discourse), this module:
1. Independently serializes raw surface syntax/tokens into canonical compact JSON
   WITHOUT reusing Python's `ProofIR` or `emit_lean`.
2. Invokes the verified Lean 4 executable (`Morph.ForwardWire.certifyForwardWireToJson`)
   backed by `Morph.ForwardWire.certifyForwardWire_sound`.
3. On verified acceptance, returns the Lean-emitted standalone theorem source
   (`translation_boundary = "verified_lean_executable"`), replacing unverified
   Python emission for that fragment while still passing the result to the
   independent Lean 4 kernel verifier.
4. On any unsupported type, construct, ambiguous TeX bar, or uncheckable step,
   fails closed with an explicit reason so the caller preserves existing
   functionality under the honest label `unverified_python_compiler_kernel_checked`.
"""

from __future__ import annotations

import ast
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import subprocess
import time
from typing import Any

FORWARD_WIRE_THEOREM_BASIS = "Morph.RawSource.certifyRawSource_sound"
BOUNDARY_VERIFIED_LEAN = "verified_lean_executable"
BOUNDARY_UNVERIFIED_PYTHON = "unverified_python_compiler_kernel_checked"


@dataclass(frozen=True)
class ForwardTranslationReceipt:
    """Audit receipt for the checked forward translation boundary."""

    applicable: bool
    certified: bool
    boundary: str
    wire_sha256: str = ""
    wire_bytes: int = 0
    lean_exit_code: int = 0
    elapsed_s: float = 0.0
    theorem_basis: str = FORWARD_WIRE_THEOREM_BASIS
    emitted_lean4: str = ""
    decl_name: str = ""
    reason: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "applicable": self.applicable,
            "certified": self.certified,
            "boundary": self.boundary,
            "wire_sha256": self.wire_sha256,
            "wire_bytes": self.wire_bytes,
            "lean_exit_code": self.lean_exit_code,
            "elapsed_s": round(self.elapsed_s, 4),
            "theorem_basis": self.theorem_basis,
            "decl_name": self.decl_name,
            "reason": self.reason,
        }


def _canonical_json(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


# ---------------------------------------------------------------------------
# Independent raw TeX tokenizer for the certified fragment (passes raw `|` /
# `\lvert` / `\rvert` tokens straight to Lean's verified `parseTexExpr`).
# ---------------------------------------------------------------------------

def _tokenize_raw_tex_expr(text: str) -> list[dict[str, Any]] | None:
    s = text.strip()
    if not s:
        return None
    toks: list[dict[str, Any]] = []
    i = 0
    n = len(s)
    while i < n:
        ch = s[i]
        if ch in " \t\r\n$":
            i += 1
            continue
        if ch == "\\":
            j = i + 1
            while j < n and s[j].isalpha():
                j += 1
            cmd = s[i:j]
            if cmd == "\\lvert":
                toks.append({"k": "lvert"})
            elif cmd == "\\rvert":
                toks.append({"k": "rvert"})
            elif cmd in ("\\cdot", "\\times"):
                toks.append({"k": "mul"})
            elif cmd in ("\\left", "\\right"):
                pass
            else:
                return None  # unsupported TeX macro -> fail closed
            i = j
            continue
        if ch.isdigit():
            j = i
            while j < n and s[j].isdigit():
                j += 1
            if j < n and s[j] == ".":
                return None  # float unsupported
            toks.append({"k": "int", "v": int(s[i:j])})
            i = j
            continue
        if ch.isalpha() or ch == "_":
            j = i
            while j < n and (s[j].isalnum() or s[j] == "_"):
                j += 1
            ident = s[i:j]
            # Reject multi-letter implicit product like `ab` outside certified fragment
            if len(ident) > 1 and not ident.startswith("abs") and "_" not in ident:
                return None
            if ident == "abs":
                return None  # use `|e|` or `\lvert e \rvert` in TeX token stream
            toks.append({"k": "var", "v": ident})
            i = j
            continue
        if ch == "+":
            toks.append({"k": "plus"})
        elif ch == "-":
            toks.append({"k": "minus"})
        elif ch == "*":
            toks.append({"k": "mul"})
        elif ch == "|":
            toks.append({"k": "bar"})
        elif ch == "(":
            toks.append({"k": "lparen"})
        elif ch == ")":
            toks.append({"k": "rparen"})
        else:
            return None  # unsupported operator (e.g., `/`, `^`) -> fail closed
        i += 1
    return toks if toks else None


def _parse_raw_cmp_prop(text: str, *, use_tex_toks: bool) -> dict[str, Any] | None:
    s = text.strip().rstrip(".")
    # Check relation operators (longest first)
    rel_patterns = [
        (r"\\leq\b|\\le\b|<=", "le"),
        (r"\\geq\b|\\ge\b|>=", "ge"),
        (r"\\neq\b|\\ne\b|!=", "ne"),
        (r"<", "lt"),
        (r">", "gt"),
        (r"==|=", "eq"),
    ]
    for pat, op in rel_patterns:
        parts = re.split(pat, s)
        if len(parts) == 2:
            lhs_t = _tokenize_raw_tex_expr(parts[0])
            rhs_t = _tokenize_raw_tex_expr(parts[1])
            if lhs_t is None or rhs_t is None:
                return None
            if use_tex_toks:
                return {
                    "k": "cmp",
                    "l": {"k": "tex_toks", "toks": lhs_t},
                    "op": op,
                    "r": {"k": "tex_toks", "toks": rhs_t},
                }
            return {
                "k": "cmp",
                "l": {"k": "tex_toks", "toks": lhs_t},
                "op": op,
                "r": {"k": "tex_toks", "toks": rhs_t},
            }
    return None


def _parse_raw_prop(text: str, prop_vars: set[str], *, use_tex_toks: bool) -> dict[str, Any] | None:
    s = text.strip().rstrip(".")
    if s in prop_vars:
        return {"k": "pvar", "v": s}
    m_imp = re.fullmatch(r"implies\s*\(\s*([A-Za-z_][A-Za-z0-9_]*)\s*,\s*([A-Za-z_][A-Za-z0-9_]*)\s*\)", s)
    if m_imp and m_imp.group(1) in prop_vars and m_imp.group(2) in prop_vars:
        return {"a": {"k": "pvar", "v": m_imp.group(1)}, "b": {"k": "pvar", "v": m_imp.group(2)}, "k": "imp"}
    return _parse_raw_cmp_prop(s, use_tex_toks=use_tex_toks)


def _infer_wire_rule(
    prop: dict[str, Any],
    ctx_by_name: dict[str, dict[str, Any]],
    deps: list[str],
    int_vars: list[str],
) -> dict[str, Any] | None:
    # 1. Exact hypothesis match
    for nm in (deps or list(ctx_by_name.keys())):
        if nm in ctx_by_name and ctx_by_name[nm] == prop:
            return {"k": "exact_hyp", "name": nm}
    # 2. Abs nonneg: `|e| >= 0` or `0 <= |e|`
    if prop.get("k") == "cmp":
        op = prop.get("op")
        l_toks = prop["l"].get("toks") if prop["l"].get("k") == "tex_toks" else None
        r_toks = prop["r"].get("toks") if prop["r"].get("k") == "tex_toks" else None
        if op == "ge" and r_toks == [{"k": "int", "v": 0}] and l_toks and len(l_toks) >= 3:
            if (l_toks[0] == {"k": "bar"} and l_toks[-1] == {"k": "bar"}) or (
                l_toks[0] == {"k": "lvert"} and l_toks[-1] == {"k": "rvert"}
            ):
                return {"e": {"k": "tex_toks", "toks": l_toks[1:-1]}, "k": "abs_nonneg"}
        if op == "le" and l_toks == [{"k": "int", "v": 0}] and r_toks and len(r_toks) >= 3:
            if (r_toks[0] == {"k": "bar"} and r_toks[-1] == {"k": "bar"}) or (
                r_toks[0] == {"k": "lvert"} and r_toks[-1] == {"k": "rvert"}
            ):
                return {"e": {"k": "tex_toks", "toks": r_toks[1:-1]}, "k": "abs_nonneg"}
    # 3. Modus ponens: `P -> Q` and `P` in context
    for nm_imp, p_imp in ctx_by_name.items():
        if p_imp.get("k") == "imp" and p_imp.get("b") == prop:
            for nm_arg, p_arg in ctx_by_name.items():
                if p_arg == p_imp.get("a"):
                    return {"arg": nm_arg, "imp": nm_imp, "k": "modus_ponens"}
    # 4. Integer parity chain (`2a <= b + 1`, `b <= 2c - 3`, `a <= c - 1`)
    if len(int_vars) == 3 and prop.get("k") == "cmp" and prop.get("op") in ("le", "ge"):
        return {"a": int_vars[0], "b": int_vars[1], "c": int_vars[2], "k": "int_parity_chain"}
    return None


def _serialize_python_independent(source: str) -> tuple[dict[str, Any] | None, str]:
    try:
        tree = ast.parse(source)
    except SyntaxError:
        return None, "outside_certified_fragment:python_syntax_error"
    if len(tree.body) != 1 or not isinstance(tree.body[0], ast.FunctionDef):
        return None, "outside_certified_fragment:python_not_single_fn"
    fn = tree.body[0]
    binders: list[dict[str, str]] = []
    prop_vars: set[str] = set()
    for arg in fn.args.args:
        if not isinstance(arg.annotation, ast.Name) or arg.annotation.id not in ("Prop", "Int"):
            return None, "outside_certified_fragment:python_unsupported_binder_type"
        binders.append({"name": arg.arg, "ty": arg.annotation.id})
        if arg.annotation.id == "Prop":
            prop_vars.add(arg.arg)
    if not isinstance(fn.returns, ast.Name) or fn.returns.id != "Prop":
        return None, "outside_certified_fragment:python_non_prop_return"

    assumptions: list[dict[str, Any]] = []
    steps: list[dict[str, Any]] = []
    ctx_by_name: dict[str, dict[str, Any]] = {}
    body = fn.body
    goal: dict[str, Any] | None = None

    while body:
        if len(body) == 1 and isinstance(body[0], ast.With):
            w = body[0]
            if len(w.items) != 1:
                return None, "outside_certified_fragment:python_multi_with"
            item = w.items[0]
            if (
                not isinstance(item.context_expr, ast.Call)
                or not isinstance(item.context_expr.func, ast.Name)
                or item.context_expr.func.id != "assume"
                or len(item.context_expr.args) != 1
                or not isinstance(item.optional_vars, ast.Name)
            ):
                return None, "outside_certified_fragment:python_unsupported_with"
            hyp_node = item.context_expr.args[0]
            if not isinstance(hyp_node, ast.Name) or hyp_node.id not in prop_vars:
                return None, "outside_certified_fragment:python_unsupported_hyp_expr"
            h_name = item.optional_vars.id
            h_prop = {"k": "pvar", "v": hyp_node.id}
            assumptions.append({"name": h_name, "prop": h_prop})
            ctx_by_name[h_name] = h_prop
            body = w.body
            continue
        if len(body) == 1 and isinstance(body[0], ast.Return) and isinstance(body[0].value, ast.Name):
            ret_nm = body[0].value.id
            if ret_nm not in ctx_by_name:
                return None, "outside_certified_fragment:python_unknown_return_hyp"
            goal = ctx_by_name[ret_nm]
            steps.append(
                {
                    "deps": [ret_nm],
                    "k": "have_named",
                    "name": "_ret",
                    "prop": goal,
                    "rule": {"k": "exact_hyp", "name": ret_nm},
                }
            )
            break
        return None, "outside_certified_fragment:python_unsupported_body_stmt"

    if goal is None:
        return None, "outside_certified_fragment:python_missing_return_goal"
    return {
        "assumptions": assumptions,
        "binders": binders,
        "frontend": "python",
        "goal": goal,
        "name": fn.name,
        "steps": steps,
    }, "ok"


def _serialize_tex_independent(source: str) -> tuple[dict[str, Any] | None, str]:
    m_thm = re.search(
        r"\\begin\{theorem\}(?:\[([^\]]+)\])?(.*?)\\end\{theorem\}", source, flags=re.S
    )
    m_prf = re.search(r"\\begin\{proof\}(.*?)\\end\{proof\}", source, flags=re.S)
    if not m_thm or not m_prf:
        return None, "outside_certified_fragment:tex_missing_theorem_or_proof"
    thm_name = (m_thm.group(1) or "tex_theorem").strip()
    stmt_body = m_thm.group(2).strip()
    prf_body = m_prf.group(1).strip()

    m_q = re.match(
        r"\\forall\s+([A-Za-z_][A-Za-z0-9_,\s]*)\s*(?:\\in|:)\s*(?:\\mathbb\{([Z])\}|\\mathrm\{(Prop)\})\s*[,:]\s*(.+)",
        stmt_body,
        flags=re.S,
    )
    if not m_q:
        return None, "outside_certified_fragment:tex_unsupported_quantifier_or_domain"
    var_names = [v.strip() for v in m_q.group(1).split(",") if v.strip()]
    ty_str = "Int" if m_q.group(2) == "Z" else "Prop"
    binders = [{"name": v, "ty": ty_str} for v in var_names]
    prop_vars = set(var_names) if ty_str == "Prop" else set()
    int_vars = var_names if ty_str == "Int" else []

    chain_parts = [p.strip() for p in re.split(r"\\implies|\\to|->", m_q.group(4).strip()) if p.strip()]
    if not chain_parts:
        return None, "outside_certified_fragment:tex_empty_statement"
    assumptions: list[dict[str, Any]] = []
    ctx_by_name: dict[str, dict[str, Any]] = {}
    for idx, part in enumerate(chain_parts[:-1], start=1):
        p_obj = _parse_raw_prop(part, prop_vars, use_tex_toks=True)
        if p_obj is None:
            return None, "outside_certified_fragment:tex_unsupported_assumption_expr"
        nm = f"h{idx}"
        assumptions.append({"name": nm, "prop": p_obj})
        ctx_by_name[nm] = p_obj
    goal = _parse_raw_prop(chain_parts[-1], prop_vars, use_tex_toks=True)
    if goal is None:
        return None, "outside_certified_fragment:tex_unsupported_goal_expr"

    steps: list[dict[str, Any]] = []
    for raw_ln in prf_body.splitlines():
        ln = raw_ln.strip()
        if not ln or ln in ("QED.", "QED"):
            continue
        m_have = re.match(r"Have\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*(.+?)\.?$", ln)
        if m_have:
            snm, sprop_txt = m_have.group(1), m_have.group(2)
            p_obj = _parse_raw_prop(sprop_txt, prop_vars, use_tex_toks=True)
            if p_obj is None:
                return None, "outside_certified_fragment:tex_unsupported_have_prop"
            rule = _infer_wire_rule(p_obj, ctx_by_name, [], int_vars)
            if rule is None:
                return None, "outside_certified_fragment:tex_unverified_have_rule"
            steps.append({"deps": [], "k": "have_named", "name": snm, "prop": p_obj, "rule": rule})
            ctx_by_name[snm] = p_obj
            continue
        if ln.startswith("Since ") and ":" not in ln:
            body_s = ln[len("Since ") :].strip().rstrip(".")
            segs = [x.strip() for x in body_s.split(",")]
            if len(segs) < 2:
                return None, "outside_certified_fragment:tex_malformed_anon_since"
            deps, sprop_txt = segs[:-1], segs[-1]
            p_obj = _parse_raw_prop(sprop_txt, prop_vars, use_tex_toks=True)
            if p_obj is None:
                return None, "outside_certified_fragment:tex_unsupported_since_prop"
            rule = _infer_wire_rule(p_obj, ctx_by_name, deps, int_vars)
            if rule is None:
                return None, "outside_certified_fragment:tex_unverified_since_rule"
            steps.append({"deps": deps, "k": "since_anon", "prop": p_obj, "rule": rule})
            continue
        return None, f"outside_certified_fragment:tex_unsupported_proof_line"

    return {
        "assumptions": assumptions,
        "binders": binders,
        "frontend": "tex",
        "goal": goal,
        "name": thm_name,
        "steps": steps,
    }, "ok"


def _serialize_discourse_independent(source: str) -> tuple[dict[str, Any] | None, str]:
    thm_name: str | None = None
    binders: list[dict[str, str]] = []
    prop_vars: set[str] = set()
    int_vars: list[str] = []
    assumptions: list[dict[str, Any]] = []
    ctx_by_name: dict[str, dict[str, Any]] = {}
    steps: list[dict[str, Any]] = []
    goal: dict[str, Any] | None = None

    for raw_ln in source.splitlines():
        ln = raw_ln.strip()
        if not ln or ln.startswith("#") or ln in ("QED.", "QED"):
            continue
        m_t = re.match(r"Theorem\s+([A-Za-z_][A-Za-z0-9_]*)\s*:$", ln)
        if m_t:
            thm_name = m_t.group(1)
            continue
        m_let = re.match(r"Let\s+([A-Za-z_][A-Za-z0-9_,\s]*)\s+in\s+(Int|Prop)\.?$", ln)
        if m_let:
            ty = m_let.group(2)
            for v in (x.strip() for x in m_let.group(1).split(",") if x.strip()):
                binders.append({"name": v, "ty": ty})
                if ty == "Prop":
                    prop_vars.add(v)
                else:
                    int_vars.append(v)
            continue
        m_assm = re.match(r"Assume\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*(.+?)\.?$", ln)
        if m_assm:
            nm, ptxt = m_assm.group(1), m_assm.group(2)
            p_obj = _parse_raw_prop(ptxt, prop_vars, use_tex_toks=True)
            if p_obj is None:
                return None, "outside_certified_fragment:discourse_unsupported_assumption"
            assumptions.append({"name": nm, "prop": p_obj})
            ctx_by_name[nm] = p_obj
            continue
        m_goal = re.match(r"Goal\s*:\s*(.+?)\.?$", ln)
        if m_goal:
            goal = _parse_raw_prop(m_goal.group(1), prop_vars, use_tex_toks=True)
            if goal is None:
                return None, "outside_certified_fragment:discourse_unsupported_goal"
            continue
        if ln.startswith("Since ") and ":" not in ln:
            body_s = ln[len("Since ") :].strip().rstrip(".")
            segs = [x.strip() for x in body_s.split(",")]
            if len(segs) < 2:
                return None, "outside_certified_fragment:discourse_malformed_anon_since"
            deps, ptxt = segs[:-1], segs[-1]
            p_obj = _parse_raw_prop(ptxt, prop_vars, use_tex_toks=True)
            if p_obj is None:
                return None, "outside_certified_fragment:discourse_unsupported_since"
            rule = _infer_wire_rule(p_obj, ctx_by_name, deps, int_vars)
            if rule is None:
                return None, "outside_certified_fragment:discourse_unverified_since_rule"
            steps.append({"deps": deps, "k": "since_anon", "prop": p_obj, "rule": rule})
            continue
        return None, "outside_certified_fragment:discourse_unsupported_line"

    if not thm_name or goal is None:
        return None, "outside_certified_fragment:discourse_missing_header_or_goal"
    return {
        "assumptions": assumptions,
        "binders": binders,
        "frontend": "discourse",
        "goal": goal,
        "name": thm_name,
        "steps": steps,
    }, "ok"


def serialize_independent_source_to_wire(
    proof_source: str,
    proof_frontend: str,
    statement_source: str | None = None,
) -> tuple[str | None, str]:
    """Independently serialize raw source to canonical wire JSON (no ProofIR/emit_lean)."""
    if statement_source is not None:
        return None, "outside_certified_fragment:separate_statement_source_not_in_wire_v1"
    if proof_frontend == "python":
        obj, reason = _serialize_python_independent(proof_source)
    elif proof_frontend == "tex":
        obj, reason = _serialize_tex_independent(proof_source)
    elif proof_frontend == "discourse":
        obj, reason = _serialize_discourse_independent(proof_source)
    else:
        return None, f"outside_certified_fragment:unknown_frontend:{proof_frontend}"
    if obj is None:
        return None, reason
    return _canonical_json(obj), "ok"


def certify_raw_forward_wire_in_lean(
    wire_json: str,
    repo_root: Path,
    *,
    timeout: int = 45,
) -> ForwardTranslationReceipt:
    """Invoke Lean's verified `Morph.ForwardWire.certifyForwardWireToJson` on raw wire JSON."""
    started = time.perf_counter()
    raw_bytes = wire_json.encode("utf-8")
    digest = hashlib.sha256(raw_bytes).hexdigest()
    lean_script = (
        "import MorphForwardWire\n"
        "open Morph.ForwardWire\n"
        f"IO.println (certifyForwardWireToJson {json.dumps(wire_json)})\n"
    )
    # Use `#eval IO.println` to print unescaped canonical JSON on one line
    lean_script = (
        "import MorphForwardWire\n"
        "open Morph.ForwardWire\n"
        f"#eval IO.println (certifyForwardWireToJson {json.dumps(wire_json)})\n"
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
        return ForwardTranslationReceipt(
            applicable=True,
            certified=False,
            boundary=BOUNDARY_UNVERIFIED_PYTHON,
            wire_sha256=digest,
            wire_bytes=len(raw_bytes),
            lean_exit_code=-1,
            elapsed_s=time.perf_counter() - started,
            reason=f"lean_forward_bridge_error:{type(exc).__name__}",
        )
    elapsed = time.perf_counter() - started
    if proc.returncode != 0:
        return ForwardTranslationReceipt(
            applicable=True,
            certified=False,
            boundary=BOUNDARY_UNVERIFIED_PYTHON,
            wire_sha256=digest,
            wire_bytes=len(raw_bytes),
            lean_exit_code=proc.returncode,
            elapsed_s=elapsed,
            reason="lean_forward_bridge_nonzero_exit",
        )
    parsed: dict[str, Any] | None = None
    for ln in proc.stdout.splitlines():
        s = ln.strip()
        if s.startswith("{") and s.endswith("}"):
            try:
                parsed = json.loads(s)
                break
            except json.JSONDecodeError:
                continue
    if not isinstance(parsed, dict):
        return ForwardTranslationReceipt(
            applicable=True,
            certified=False,
            boundary=BOUNDARY_UNVERIFIED_PYTHON,
            wire_sha256=digest,
            wire_bytes=len(raw_bytes),
            lean_exit_code=proc.returncode,
            elapsed_s=elapsed,
            reason="lean_forward_bridge_unparseable_output",
        )
    if parsed.get("ok") is True and isinstance(parsed.get("emitted_lean4"), str) and parsed["emitted_lean4"].strip():
        return ForwardTranslationReceipt(
            applicable=True,
            certified=True,
            boundary=BOUNDARY_VERIFIED_LEAN,
            wire_sha256=digest,
            wire_bytes=len(raw_bytes),
            lean_exit_code=proc.returncode,
            elapsed_s=elapsed,
            emitted_lean4=parsed["emitted_lean4"],
            decl_name=str(parsed.get("decl_name", "")),
            reason="certified_by_verified_lean_executable",
        )
    return ForwardTranslationReceipt(
        applicable=True,
        certified=False,
        boundary=BOUNDARY_UNVERIFIED_PYTHON,
        wire_sha256=digest,
        wire_bytes=len(raw_bytes),
        lean_exit_code=proc.returncode,
        elapsed_s=elapsed,
        reason=f"rejected_by_verified_lean_executable:{parsed.get('error', 'unknown')}",
    )


def _maybe_in_certified_raw_fragment(proof_source: str, proof_frontend: str) -> tuple[bool, str]:
    """Cheap non-authoritative fast-path prefilter to skip `lake` startup on obviously
    out-of-fragment inputs. Never acts as a semantic trust step: Lean's
    `Morph.RawSource.certifyRawSource` independently lexes, parses, checks, and
    emits from the exact raw `proof_source` bytes."""
    if proof_frontend == "python":
        if "with assume(" not in proof_source or "return " not in proof_source:
            return False, "outside_certified_fragment:python_not_scoped_assume_return"
        if any(tok in proof_source for tok in ("**", "have(", "if ", "for ", "Real", "Rat", "Nat", "Mat2")):
            return False, "outside_certified_fragment:python_unsupported_construct"
        return True, "candidate"
    if proof_frontend == "tex":
        if "\\begin{theorem}[" not in proof_source or "\\begin{proof}" not in proof_source:
            return False, "outside_certified_fragment:tex_missing_env"
        if (
            "\\mathbb{Z}" not in proof_source
            and "\\mathbb{N}" not in proof_source
            and "\\mathrm{Prop}" not in proof_source
        ):
            return False, "outside_certified_fragment:tex_unsupported_domain"
        if any(tok in proof_source for tok in ("\\mathbb{R}", "\\mathbb{Q}", "\\frac", "^", "\\sum")):
            return False, "outside_certified_fragment:tex_unsupported_construct"
        return True, "candidate"
    if proof_frontend == "discourse":
        if "Theorem " not in proof_source or "Goal:" not in proof_source:
            return False, "outside_certified_fragment:discourse_missing_header"
        if any(tok in proof_source for tok in ("Real", "Rat", "Nat", "Mat2", "Consider two cases", "By induction", "^")):
            return False, "outside_certified_fragment:discourse_unsupported_construct"
        return True, "candidate"
    return False, f"outside_certified_fragment:unknown_frontend:{proof_frontend}"


def certify_raw_source_in_lean(
    proof_source: str,
    proof_frontend: str,
    repo_root: Path,
    *,
    timeout: int = 45,
) -> ForwardTranslationReceipt:
    """Invoke Lean's verified `Morph.RawSource.certifyRawSourceToJson` directly on
    the exact unmodified raw source string (zero Python serializer in trust boundary)."""
    started = time.perf_counter()
    raw_bytes = proof_source.encode("utf-8")
    digest = hashlib.sha256(raw_bytes).hexdigest()
    lean_script = (
        "import MorphRawSourceParser\n"
        "open Morph.RawSource\n"
        f"#eval IO.println (certifyRawSourceToJson {json.dumps(proof_frontend)} {json.dumps(proof_source)})\n"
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
        return ForwardTranslationReceipt(
            applicable=True,
            certified=False,
            boundary=BOUNDARY_UNVERIFIED_PYTHON,
            wire_sha256=digest,
            wire_bytes=len(raw_bytes),
            lean_exit_code=-1,
            elapsed_s=time.perf_counter() - started,
            reason=f"lean_raw_source_bridge_error:{type(exc).__name__}",
        )
    elapsed = time.perf_counter() - started
    if proc.returncode != 0:
        return ForwardTranslationReceipt(
            applicable=True,
            certified=False,
            boundary=BOUNDARY_UNVERIFIED_PYTHON,
            wire_sha256=digest,
            wire_bytes=len(raw_bytes),
            lean_exit_code=proc.returncode,
            elapsed_s=elapsed,
            reason="lean_raw_source_bridge_nonzero_exit",
        )
    parsed: dict[str, Any] | None = None
    for ln in proc.stdout.splitlines():
        s = ln.strip()
        if s.startswith("{") and s.endswith("}"):
            try:
                parsed = json.loads(s)
                break
            except json.JSONDecodeError:
                continue
    if not isinstance(parsed, dict):
        return ForwardTranslationReceipt(
            applicable=True,
            certified=False,
            boundary=BOUNDARY_UNVERIFIED_PYTHON,
            wire_sha256=digest,
            wire_bytes=len(raw_bytes),
            lean_exit_code=proc.returncode,
            elapsed_s=elapsed,
            reason="lean_raw_source_bridge_unparseable_output",
        )
    if parsed.get("ok") is True and isinstance(parsed.get("emitted_lean4"), str) and parsed["emitted_lean4"].strip():
        return ForwardTranslationReceipt(
            applicable=True,
            certified=True,
            boundary=BOUNDARY_VERIFIED_LEAN,
            wire_sha256=digest,
            wire_bytes=len(raw_bytes),
            lean_exit_code=proc.returncode,
            elapsed_s=elapsed,
            emitted_lean4=parsed["emitted_lean4"],
            decl_name=str(parsed.get("decl_name", "")),
            reason="certified_by_verified_lean_raw_source_executable",
        )
    return ForwardTranslationReceipt(
        applicable=True,
        certified=False,
        boundary=BOUNDARY_UNVERIFIED_PYTHON,
        wire_sha256=digest,
        wire_bytes=len(raw_bytes),
        lean_exit_code=proc.returncode,
        elapsed_s=elapsed,
        reason=f"rejected_by_verified_lean_executable:{parsed.get('error', 'unknown')}",
    )


NAT_RAW_THEOREM_BASIS = "Morph.NatArith.certifyRawNatSource_sound"


def certify_raw_nat_source_in_lean(
    proof_source: str,
    repo_root: Path,
    *,
    timeout: int = 45,
) -> ForwardTranslationReceipt:
    r"""Invoke Lean's verified `Morph.NatArith.certifyRawNatSourceToJson` directly on
    unmodified raw `\mathbb{N}` TeX source (exact Lean truncated `Nat.sub` semantics)."""
    started = time.perf_counter()
    raw_bytes = proof_source.encode("utf-8")
    digest = hashlib.sha256(raw_bytes).hexdigest()
    lean_script = (
        "import MorphNatArithmetic\n"
        "open Morph.NatArith\n"
        f"#eval IO.println (certifyRawNatSourceToJson {json.dumps(proof_source)})\n"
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
        return ForwardTranslationReceipt(
            applicable=True,
            certified=False,
            boundary=BOUNDARY_UNVERIFIED_PYTHON,
            wire_sha256=digest,
            wire_bytes=len(raw_bytes),
            lean_exit_code=-1,
            elapsed_s=time.perf_counter() - started,
            theorem_basis=NAT_RAW_THEOREM_BASIS,
            reason=f"lean_nat_raw_bridge_error:{type(exc).__name__}",
        )
    elapsed = time.perf_counter() - started
    if proc.returncode != 0:
        return ForwardTranslationReceipt(
            applicable=True,
            certified=False,
            boundary=BOUNDARY_UNVERIFIED_PYTHON,
            wire_sha256=digest,
            wire_bytes=len(raw_bytes),
            lean_exit_code=proc.returncode,
            elapsed_s=elapsed,
            theorem_basis=NAT_RAW_THEOREM_BASIS,
            reason="lean_nat_raw_bridge_nonzero_exit",
        )
    parsed: dict[str, Any] | None = None
    for ln in proc.stdout.splitlines():
        s = ln.strip()
        if s.startswith("{") and s.endswith("}"):
            try:
                parsed = json.loads(s)
                break
            except json.JSONDecodeError:
                continue
    if not isinstance(parsed, dict):
        return ForwardTranslationReceipt(
            applicable=True,
            certified=False,
            boundary=BOUNDARY_UNVERIFIED_PYTHON,
            wire_sha256=digest,
            wire_bytes=len(raw_bytes),
            lean_exit_code=proc.returncode,
            elapsed_s=elapsed,
            theorem_basis=NAT_RAW_THEOREM_BASIS,
            reason="lean_nat_raw_bridge_unparseable_output",
        )
    if parsed.get("ok") is True and isinstance(parsed.get("emitted_lean4"), str) and parsed["emitted_lean4"].strip():
        return ForwardTranslationReceipt(
            applicable=True,
            certified=True,
            boundary=BOUNDARY_VERIFIED_LEAN,
            wire_sha256=digest,
            wire_bytes=len(raw_bytes),
            lean_exit_code=proc.returncode,
            elapsed_s=elapsed,
            theorem_basis=NAT_RAW_THEOREM_BASIS,
            emitted_lean4=parsed["emitted_lean4"],
            decl_name=str(parsed.get("decl_name", "")),
            reason="certified_by_verified_lean_nat_raw_executable",
        )
    return ForwardTranslationReceipt(
        applicable=True,
        certified=False,
        boundary=BOUNDARY_UNVERIFIED_PYTHON,
        wire_sha256=digest,
        wire_bytes=len(raw_bytes),
        lean_exit_code=proc.returncode,
        elapsed_s=elapsed,
        theorem_basis=NAT_RAW_THEOREM_BASIS,
        reason=f"rejected_by_verified_lean_nat_executable:{parsed.get('error', 'unknown')}",
    )


def try_verified_forward_translation(
    proof_source: str,
    proof_frontend: str,
    repo_root: Path,
    *,
    statement_source: str | None = None,
    timeout: int = 45,
) -> ForwardTranslationReceipt:
    r"""Attempt production checked translation via verified Lean raw-source executable.

    Passes the exact unmodified `proof_source` directly to Lean (`MorphRawSourceParser`
    or `MorphNatArithmetic` for `\mathbb{N}`), eliminating Python's source-to-JSON
    serializer from the trust boundary. Fails closed outside the certified fragment.
    """
    if statement_source is not None:
        return ForwardTranslationReceipt(
            applicable=False,
            certified=False,
            boundary=BOUNDARY_UNVERIFIED_PYTHON,
            reason="outside_certified_fragment:separate_statement_source_not_in_raw_parser_v1",
        )
    maybe_ok, reason = _maybe_in_certified_raw_fragment(proof_source, proof_frontend)
    if not maybe_ok:
        return ForwardTranslationReceipt(
            applicable=False,
            certified=False,
            boundary=BOUNDARY_UNVERIFIED_PYTHON,
            reason=reason,
        )
    if proof_frontend == "tex" and "\\mathbb{N}" in proof_source:
        return certify_raw_nat_source_in_lean(proof_source, repo_root, timeout=timeout)
    return certify_raw_source_in_lean(proof_source, proof_frontend, repo_root, timeout=timeout)
