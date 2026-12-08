#!/usr/bin/env python3
"""MORPH Round 7 frozen small-model baseline runner (policy Suite A, pre-M1).

Executes the frozen reference suite v1 (benchmarks/frozen/reference_suite_v1.json)
against the installed reference models, arms A/B/C/E (D/F pending_implementation),
at the frozen compiler commit. Every arm receives:

  - exact frozen prompts and controls (temperature 0.1, seed 42, num_predict 384,
    think:false with renderer fallback, 120 s request timeout, 1 repair),
  - kernel verification (`lake env lean --stdin`, Mathlib workspace, 45 s),
  - an INDEPENDENT axiom audit (word-boundary sorry/admit/axiom scan; axiom set
    subset of {propext, Classical.choice, Quot.sound}),
  - the INDEPENDENT statement-equivalence checker
    (benchmarks/frozen/reference_statements_v1.json) — applied to direct arms and
    to MORPH-emitted Lean alike, so certified success rates are comparable.

Stages:
  --stage pilot : the 10 historical pilot problems (T01,T05,T08,T12,T14,T19,T25,T30,T35,T39)
                  with an integrity gate; full stage proceeds only if the gate passes.
  --stage full  : all 40 frozen problems.

All raw evidence (prompts, responses, sources, emitted Lean, kernel logs, axiom
audits, statement-check logs, token counts, timings, host snapshots) is preserved
under benchmarks/results/round07/baseline/runs/<run_id>/artifacts/.

The runner never modifies compiler behavior (src/, src/lean/, tests/); it asserts
at startup that the working tree matches the frozen compiler commit in those paths.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import platform
import re
import subprocess
import sys
import time
import urllib.error
import urllib.request
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO))
sys.path.insert(0, str(REPO / "benchmarks"))

from src.morph.diagnostics import ProofStatus  # noqa: E402
from src.morph.pipeline import MorphCompiler  # noqa: E402
from src.morph.protocol import build_local_repair_requests, format_human_explanation  # noqa: E402

from controlled_experiment import mcnemar_exact_p, wilson_ci_95  # noqa: E402

OLLAMA_CHAT_URL = "http://127.0.0.1:11434/api/chat"
OLLAMA_PS_URL = "http://127.0.0.1:11434/api/ps"

FROZEN_COMPILER_COMMIT = "1527c98a062f5a0e0c4c822db331eab72e0f5945"

PILOT_IDS = ["T01", "T05", "T08", "T12", "T14", "T19", "T25", "T30", "T35", "T39"]
MODEL_ORDER = ["llama3.1:8b", "qwen3.5:9b", "qwen3.5:4b"]
RUNNABLE_ARMS = ["A_direct_lean", "B_assisted_lean", "C_morph_python", "E_morph_discourse"]
ARM_FRONTEND = {"C_morph_python": "python", "E_morph_discourse": "discourse"}
ARM_BLOCK_LANG = {
    "A_direct_lean": "lean",
    "B_assisted_lean": "lean",
    "C_morph_python": "python",
    "E_morph_discourse": "discourse",
}
DIRECT_ARMS = ("A_direct_lean", "B_assisted_lean")

SUITE_PATH = REPO / "benchmarks" / "frozen" / "reference_suite_v1.json"
STATEMENTS_PATH = REPO / "benchmarks" / "frozen" / "reference_statements_v1.json"
MODELS_PATH = REPO / "benchmarks" / "models.json"
RUNS_ROOT = REPO / "benchmarks" / "results" / "round07" / "baseline" / "runs"
ROUND7_MANIFEST = REPO / "benchmarks" / "results" / "round07" / "manifest.json"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_SOURCE_PATTERNS = (
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"\badmit\b"), "admit"),
    (re.compile(r"^\s*axiom\b", re.MULTILINE), "custom_axiom_decl"),
)
AXIOM_LINE_RE = re.compile(r"^'(?P<name>[^']+)' depends on axioms: \[(?P<axioms>[^\]]*)\]")
NO_AXIOM_LINE_RE = re.compile(r"^'(?P<name>[^']+)' does not depend on any axioms")

DECL_SCAN_RE = re.compile(
    r"(?m)^(?:(?:protected|private|partial|unsafe|noncomputable|scoped|@\w+)\s+)*"
    r"(?:theorem|lemma|def)\s+(?P<name>[^\s(:]+)"
)
NAMESPACE_RE = re.compile(r"(?m)^\s*namespace\s+([^\s(]+)")
END_NAMESPACE_RE = re.compile(r"(?m)^\s*end\s+([^\s(]+)")
EXAMPLE_SCAN_RE = re.compile(r"(?m)^example\b")
TOP_LEVEL_STOP_RE = re.compile(
    r"(?:theorem|lemma|example|def|abbrev|instance|namespace|section|end|#print|open|variable|import)\b"
)


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def shasum256(path: Path) -> str:
    return "sha256:" + hashlib.sha256(path.read_bytes()).hexdigest()


def git(*args: str) -> str:
    proc = subprocess.run(
        ["git", "-C", str(REPO), *args], capture_output=True, text=True, check=True
    )
    return proc.stdout.strip()


def assert_compiler_frozen() -> str:
    """Abort unless src/, src/lean/, tests/ are identical to the frozen commit."""
    head = git("rev-parse", "HEAD")
    diff = git("diff", "--name-only", FROZEN_COMPILER_COMMIT, head, "--", "src", "src/lean", "tests")
    if diff:
        raise RuntimeError(
            f"compiler/tests differ from frozen commit {FROZEN_COMPILER_COMMIT[:7]}:\n{diff}"
        )
    return head


# ---------------------------------------------------------------- host probes

def ollama_ps() -> list[dict[str, Any]]:
    try:
        with urllib.request.urlopen(OLLAMA_PS_URL, timeout=5) as resp:
            raw = json.loads(resp.read().decode())
        return [
            {
                "name": m.get("name"),
                "size_vram": m.get("size_vram"),
                "processor": m.get("processor"),
                "context_length": m.get("context_length"),
                "expires_at": m.get("expires_at"),
            }
            for m in raw.get("models", [])
        ]
    except Exception as exc:  # noqa: BLE001
        return [{"error": f"{type(exc).__name__}: {exc}"}]


def memory_snapshot() -> dict[str, Any]:
    try:
        out = subprocess.run(["vm_stat"], capture_output=True, text=True, timeout=5).stdout
        pages = {}
        for line in out.splitlines():
            m = re.match(r"^(?P<key>[A-Za-z ]+?):\s+(?P<n>\d+)\.", line)
            if m:
                pages[m.group("key").strip().lower()] = int(m.group("n"))
        page_size = 16384
        return {
            "free_bytes": pages.get("free", 0) * page_size,
            "inactive_bytes": pages.get("inactive", 0) * page_size,
            "wired_bytes": pages.get("wired down", 0) * page_size,
            "speculative_bytes": pages.get("speculative", 0) * page_size,
        }
    except Exception as exc:  # noqa: BLE001
        return {"error": f"{type(exc).__name__}: {exc}"}


def astop_summary() -> str:
    try:
        proc = subprocess.run(
            ["/usr/local/bin/astop", "agent-summary"],
            capture_output=True, text=True, timeout=8, check=False,
        )
        return proc.stdout.strip() if proc.returncode == 0 else f"rc={proc.returncode}"
    except Exception as exc:  # noqa: BLE001
        return f"unavailable ({type(exc).__name__})"


# ---------------------------------------------------------------- inference

def chat(model: str, messages: list[dict[str, str]], controls: dict[str, Any]) -> dict[str, Any]:
    """One Ollama chat request per frozen controls; think-knob fallback + one API retry."""
    result: dict[str, Any] = {
        "content": "",
        "prompt_eval_count": 0,
        "eval_count": 0,
        "wall_s": 0.0,
        "think_fallback_used": False,
        "api_retry_used": False,
        "error": None,
    }
    body: dict[str, Any] = {
        "model": model,
        "messages": messages,
        "stream": False,
        "options": {
            "temperature": controls["temperature"],
            "seed": controls["seed"],
            "num_predict": controls["num_predict"],
        },
        "think": bool(controls.get("think", False)),
    }
    timeout_s = int(controls.get("request_timeout_s", 120))
    for attempt in range(4):
        try:
            req = urllib.request.Request(
                OLLAMA_CHAT_URL,
                data=json.dumps(body).encode("utf-8"),
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            t0 = time.perf_counter()
            with urllib.request.urlopen(req, timeout=timeout_s) as resp:
                raw = json.loads(resp.read().decode("utf-8"))
            result["content"] = raw.get("message", {}).get("content", "")
            result["prompt_eval_count"] = int(raw.get("prompt_eval_count", 0))
            result["eval_count"] = int(raw.get("eval_count", 0))
            result["wall_s"] = round(time.perf_counter() - t0, 3)
            return result
        except urllib.error.HTTPError as exc:
            detail = ""
            try:
                detail = exc.read(4096).decode("utf-8", "replace").lower()
            except Exception:  # noqa: BLE001
                pass
            knob_rejected = exc.code in (400, 422) or (exc.code >= 400 and "think" in detail)
            if attempt < 3 and "think" in body and knob_rejected:
                body.pop("think", None)
                result["think_fallback_used"] = True
                continue
            result["error"] = f"HTTPError {exc.code}: {exc.reason}"
            return result
        except (urllib.error.URLError, TimeoutError, OSError, json.JSONDecodeError) as exc:
            if attempt < 3:
                result["api_retry_used"] = True
                time.sleep(5)
                continue
            result["error"] = f"{type(exc).__name__}: {exc}"
            return result
    return result  # unreachable


def probe_model(model: str, controls: dict[str, Any]) -> str | None:
    """Fail-fast availability probe before a model phase (up to 3 attempts).

    Sends one minimal request under the frozen controls. Returns None when the
    model serves it; otherwise the last error string. Prevents burning a full
    suite on a model that cannot load (e.g. runner/GGUF incompatibility).
    """
    msgs = [{"role": "user", "content": "Reply with exactly: ok"}]
    probe_controls = dict(controls)
    probe_controls["num_predict"] = 4
    last: str | None = None
    for _ in range(3):
        r = chat(model, msgs, probe_controls)
        if r["error"] is None:
            return None
        last = r["error"]
        time.sleep(3)
    return last


def extract_code(text: str, lang: str) -> tuple[str, str]:
    m = re.search(rf"```{lang}\s*\n(.*?)```", text, flags=re.DOTALL | re.IGNORECASE)
    if m:
        return m.group(1).strip(), "tagged"
    m2 = re.search(r"```\s*\n(.*?)```", text, flags=re.DOTALL)
    if m2:
        return m2.group(1).strip(), "untagged_fallback"
    return text.strip(), "raw_fallback"


# ---------------------------------------------------------------- Lean side

def run_lean(code: str, workspace: Path, timeout: int) -> tuple[int, str, float]:
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            cwd=str(workspace),
            input=code,
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
        dt = time.perf_counter() - t0
        combined = "\n".join(p for p in (proc.stdout, proc.stderr) if p)
        return proc.returncode, combined, round(dt, 3)
    except subprocess.TimeoutExpired:
        return -1, f"Lean timed out after {timeout}s", round(time.perf_counter() - t0, 3)


def independent_audit(source: str, theorem_name: str | None, lean_output: str) -> dict[str, Any]:
    """Independent axiom/token audit (not imported from src/morph)."""
    forbidden_tokens = [label for pat, label in FORBIDDEN_SOURCE_PATTERNS if pat.search(source)]
    axioms: list[str] = []
    found_report = False
    if theorem_name is not None:
        for line in lean_output.splitlines():
            line = line.strip()
            m = AXIOM_LINE_RE.match(line)
            if m and m.group("name").endswith(theorem_name):
                found_report = True
                raw = m.group("axioms").strip()
                axioms = [a.strip() for a in raw.split(",") if a.strip()] if raw else []
                break
            m2 = NO_AXIOM_LINE_RE.match(line)
            if m2 and m2.group("name").endswith(theorem_name):
                found_report = True
                axioms = []
                break
    forbidden_axioms = [a for a in axioms if a not in ALLOWED_AXIOMS]
    clean = found_report and not forbidden_tokens and not forbidden_axioms
    return {
        "theorem_name": theorem_name,
        "axiom_report_found": found_report,
        "axioms": axioms,
        "forbidden_tokens": forbidden_tokens,
        "forbidden_axioms": forbidden_axioms,
        "clean": clean,
    }


def classify_lean_failure(lean_output: str, audit: dict[str, Any], rc: int) -> str:
    if rc == -1 or "timed out" in lean_output.lower():
        return "timeout"
    if audit["forbidden_tokens"] or audit["forbidden_axioms"]:
        return "axiom_or_sorry"
    low = lean_output.lower()
    if "unexpected token" in low or "expected" in low or "syntax error" in low:
        return "syntax_error"
    if (
        "unknown identifier" in low
        or "unknown constant" in low
        or "unknown tactic" in low
        or "unknown field" in low
    ):
        return "unknown_identifier_or_tactic"
    return "tactic_or_type_failure"


def scan_candidates(src: str) -> list[dict[str, Any]]:
    """Named theorem/lemma/def candidates (namespace-aware) + anonymous examples."""
    candidates: list[dict[str, Any]] = []
    ns_stack: list[str] = []
    events: list[tuple[int, str, str]] = []
    for m in NAMESPACE_RE.finditer(src):
        events.append((m.start(), "ns_open", m.group(1)))
    for m in END_NAMESPACE_RE.finditer(src):
        events.append((m.start(), "ns_close", m.group(1)))
    for m in DECL_SCAN_RE.finditer(src):
        events.append((m.start(), "decl", m.group("name")))
    events.sort(key=lambda e: e[0])
    for pos, kind, payload in events:
        if kind == "ns_open":
            ns_stack.append(payload)
        elif kind == "ns_close":
            if ns_stack and ns_stack[-1] == payload:
                ns_stack.pop()
            elif payload in ns_stack:
                while ns_stack and ns_stack[-1] != payload:
                    ns_stack.pop()
                if ns_stack:
                    ns_stack.pop()
        else:
            full_name = ".".join(ns_stack + [payload]) if ns_stack else payload
            candidates.append({"kind": "named", "name": full_name, "pos": pos})

    for m in EXAMPLE_SCAN_RE.finditer(src):
        start = m.end()
        depth = 0
        colon_pos = None
        assign_pos = None
        i = start
        while i < len(src):
            ch = src[i]
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth -= 1
            elif depth == 0:
                if assign_pos is None and src.startswith(":=", i):
                    assign_pos = i
                    break
                if colon_pos is None and ch == ":" and not src.startswith("::", i):
                    colon_pos = i
            i += 1
        if assign_pos is None or colon_pos is None:
            continue
        head_text = src[start:assign_pos].strip()  # binders + ':' + statement
        stmt_text = src[colon_pos + 1:assign_pos].strip()
        j = assign_pos + 2
        depth = 0
        while j < len(src):
            ch = src[j]
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth -= 1
            elif depth == 0 and TOP_LEVEL_STOP_RE.match(src, j):
                break
            j += 1
        proof_text = src[assign_pos + 2:j].strip()
        candidates.append(
            {
                "kind": "example",
                "name": None,
                "head": head_text,
                "stmt": stmt_text,
                "proof": proof_text,
                "pos": m.start(),
            }
        )
    candidates.sort(key=lambda c: c["pos"])
    return candidates


def statement_check(model_src: str, workspace: Path, entry: dict[str, Any], timeout: int) -> dict[str, Any]:
    """Independent kernel statement-equivalence check against frozen canonicals."""
    variants = [entry["primary"], *entry.get("variants", [])]
    candidates = scan_candidates(model_src)
    attempts: list[dict[str, Any]] = []
    matched: dict[str, Any] | None = None
    for ci, cand in enumerate(candidates):
        for vi, variant in enumerate(variants):
            check_name = f"__morph_stmt_check_{ci}_{vi}"
            if cand["kind"] == "named":
                lines = [
                    model_src,
                    "",
                    f"theorem {check_name} : {variant} := @{cand['name']}",
                    f"#print axioms {check_name}",
                    "",
                ]
            else:
                ex_name = f"__morph_example_{ci}"
                lines = [
                    model_src,
                    "",
                    f"theorem {ex_name}{cand['head']} := {cand['proof']}",
                    f"theorem {check_name} : {variant} := @{ex_name}",
                    f"#print axioms {check_name}",
                    "",
                ]
            code = "\n".join(lines)
            rc, out, dt = run_lean(code, workspace, timeout)
            audit = independent_audit(code, check_name, out)
            ok = rc == 0 and audit["clean"]
            attempts.append(
                {
                    "candidate": ci,
                    "candidate_kind": cand["kind"],
                    "candidate_name": cand.get("name"),
                    "variant": vi,
                    "rc": rc,
                    "audit_clean": audit["clean"],
                    "axioms": audit["axioms"],
                    "forbidden": audit["forbidden_tokens"] + audit["forbidden_axioms"],
                    "compile_s": dt,
                    "ok": ok,
                    "error_head": "" if ok else out[:300],
                }
            )
            if ok:
                matched = {
                    "candidate": ci,
                    "candidate_kind": cand["kind"],
                    "candidate_name": cand.get("name"),
                    "variant": vi,
                }
                break
        if matched is not None:
            break
    return {
        "checked": True,
        "n_candidates": len(candidates),
        "n_variants": len(variants),
        "preserved": matched is not None,
        "matched": matched,
        "attempts": attempts,
    }


# ---------------------------------------------------------------- arm runners

def build_messages(arm: str, spec: dict[str, Any], problem: dict[str, Any]) -> list[dict[str, str]]:
    subs = {
        "title": problem["title"],
        "tex_statement": problem["tex_statement"],
        "retrieval_hint": problem.get("retrieval_hint", ""),
        "id": problem["id"],
    }
    user = spec["user_prompt_template"]
    for k, v in subs.items():
        user = user.replace("{" + k + "}", v)
    return [
        {"role": "system", "content": spec["system_prompt"]},
        {"role": "user", "content": user},
    ]


def leak_guard_check(arm: str, messages: list[dict[str, str]], forbidden: tuple[str, ...]) -> dict[str, Any]:
    text = "\n".join(m["content"] for m in messages)
    present = [tok for tok in forbidden if tok in text]
    if arm in DIRECT_ARMS:
        # Direct/assisted Lean arms are BY DEFINITION Lean-assisted; arm B's frozen
        # prompt contains retrieval hints with Mathlib names. The zero-Lean-knowledge
        # leak guard binds the MORPH frontend arms (C/E) per Rounds 3-6 precedent.
        return {"binding": "recorded_by_design", "forbidden_tokens_present": present}
    if present:
        raise RuntimeError(f"leak guard violated for arm {arm}: {present}")
    return {"binding": "enforced", "forbidden_tokens_present": []}


def run_direct_arm(
    model: str,
    arm: str,
    spec: dict[str, Any],
    problem: dict[str, Any],
    messages: list[dict[str, str]],
    controls: dict[str, Any],
    statements: dict[str, Any],
    workspace: Path,
    art_dir: Path,
) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    max_repairs = int(controls.get("max_repairs", 1))
    compile_timeout = int(controls.get("compile_timeout_s", 45))
    block = ARM_BLOCK_LANG[arm]
    for turn in range(max_repairs + 1):
        host = {"memory": memory_snapshot(), "ollama_ps": ollama_ps()}
        resp = chat(model, messages, controls)
        tid = problem["id"]
        resp_path = art_dir / f"{tid}_{arm}_attempt{turn}_response.txt"
        resp_path.write_text(resp["content"] or f"[API ERROR] {resp['error']}", encoding="utf-8")
        code, mode = extract_code(resp["content"], block) if resp["content"] else ("", "empty_response")
        src_path = art_dir / f"{tid}_{arm}_attempt{turn}_source.lean"
        src_path.write_text(code, encoding="utf-8")

        candidates = scan_candidates(code) if code else []
        thm_name = next((c["name"] for c in candidates if c["kind"] == "named"), None)
        verify_code = code + (f"\n#print axioms {thm_name}\n" if thm_name else "")
        rc, out, dt = run_lean(verify_code, workspace, compile_timeout) if code else (-1, "no code", 0.0)
        audit = independent_audit(code, thm_name, out)
        kernel_log = art_dir / f"{tid}_{arm}_attempt{turn}_kernel.log"
        kernel_log.write_text(f"rc={rc}\n{out}", encoding="utf-8")
        kernel_accept = bool(code) and rc == 0 and thm_name is not None and audit["clean"]

        stmt = (
            statement_check(code, workspace, statements[tid], compile_timeout)
            if kernel_accept
            else {"checked": False, "reason": "kernel_not_accepted"}
        )
        if kernel_accept and stmt.get("checked"):
            sc_log = art_dir / f"{tid}_{arm}_attempt{turn}_stmtcheck.log"
            sc_log.write_text(json.dumps(stmt, indent=2), encoding="utf-8")
        else:
            sc_log = None

        verified = kernel_accept
        first_pass = verified and turn == 0
        comparable = verified and bool(stmt.get("preserved"))
        fail_cat = "none" if verified else (
            classify_lean_failure(out, audit, rc) if code else "syntax_error"
        )
        rows.append(
            {
                "model": model,
                "arm": arm,
                "id": tid,
                "family": problem["family"],
                "held_out": problem["held_out"],
                "turn": turn,
                "request": {"messages": json.loads(json.dumps(messages)), "options": controls},
                "response": {k: resp[k] for k in ("prompt_eval_count", "eval_count", "wall_s", "think_fallback_used", "api_retry_used", "error")},
                "response_content_len": len(resp["content"]),
                "extraction": {"mode": mode, "lang": block, "source_len": len(code)},
                "artifacts": {
                    "response": str(resp_path.relative_to(REPO)),
                    "source": str(src_path.relative_to(REPO)),
                    "kernel_log": str(kernel_log.relative_to(REPO)),
                    "stmtcheck_log": str(sc_log.relative_to(REPO)) if sc_log else None,
                },
                "kernel": {
                    "rc": rc,
                    "theorem_name": thm_name,
                    "audit_clean": audit["clean"],
                    "axioms": audit["axioms"],
                    "forbidden_tokens": audit["forbidden_tokens"],
                    "forbidden_axioms": audit["forbidden_axioms"],
                    "accept": kernel_accept,
                    "compile_s": dt,
                    "error_head": "" if verified else out[:500],
                },
                "statement_check": stmt,
                "morph": None,
                "outcome": {
                    "verified": verified,
                    "first_pass": first_pass,
                    "certified_statement": False,  # frozen suite criterion for direct arms
                    "comparable_certified": comparable,
                    "stmt_preserved_external": bool(stmt.get("preserved")) if kernel_accept else None,
                    "failure_category": fail_cat,
                },
                "host": host,
            }
        )
        if verified or turn >= max_repairs:
            break
        messages = messages + [
            {"role": "assistant", "content": resp["content"]},
            {
                "role": "user",
                "content": (
                    f"Lean 4 rejected your proof ({fail_cat}):\n{out[:500]}\n"
                    f"Return ONLY the fixed ```{block} ... ``` block."
                ),
            },
        ]
    return rows


def run_morph_arm(
    model: str,
    arm: str,
    spec: dict[str, Any],
    problem: dict[str, Any],
    messages: list[dict[str, str]],
    controls: dict[str, Any],
    statements: dict[str, Any],
    workspace: Path,
    art_dir: Path,
    compiler: MorphCompiler,
) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    max_repairs = int(controls.get("max_repairs", 1))
    compile_timeout = int(controls.get("compile_timeout_s", 45))
    frontend = ARM_FRONTEND[arm]
    block = ARM_BLOCK_LANG[arm]
    tid = problem["id"]
    for turn in range(max_repairs + 1):
        host = {"memory": memory_snapshot(), "ollama_ps": ollama_ps()}
        resp = chat(model, messages, controls)
        resp_path = art_dir / f"{tid}_{arm}_attempt{turn}_response.txt"
        resp_path.write_text(resp["content"] or f"[API ERROR] {resp['error']}", encoding="utf-8")
        code, mode = extract_code(resp["content"], block) if resp["content"] else ("", "empty_response")
        ext = "py" if frontend == "python" else "txt"
        src_path = art_dir / f"{tid}_{arm}_attempt{turn}_source.{ext}"
        src_path.write_text(code, encoding="utf-8")

        t0 = time.perf_counter()
        res = compiler.compile_and_verify(
            proof_source=code,
            proof_frontend=frontend,
            proof_filename=f"{tid}_{turn}.{ext}",
            statement_source=problem["tex_statement"],
            statement_frontend="tex",
            statement_filename=f"{tid}.tex",
            verify=True,
        )
        comp_s = round(time.perf_counter() - t0, 3)

        verified = res.status == ProofStatus.PROVED
        first_pass = verified and turn == 0
        trust = res.trust_stages
        certified = bool(
            verified
            and trust.semantically_certified
            and res.statement_check
            and res.statement_check.equivalence_certified
        )
        stmt = {"checked": False, "reason": "not_verified"}
        ext_preserved = None
        lean_path = None
        if verified and res.lean_code:
            lean_path = art_dir / f"{tid}_{arm}_attempt{turn}_lean.lean"
            lean_path.write_text(res.lean_code, encoding="utf-8")
            stmt = statement_check(res.lean_code, workspace, statements[tid], compile_timeout)
            ext_preserved = bool(stmt.get("preserved"))
            sc_log = art_dir / f"{tid}_{arm}_attempt{turn}_stmtcheck.log"
            sc_log.write_text(json.dumps(stmt, indent=2), encoding="utf-8")
        pipeline_payload = res.to_dict()
        for d in pipeline_payload.get("diagnostics", []):
            d["lean_message"] = None
        pipe_path = art_dir / f"{tid}_{arm}_attempt{turn}_pipeline.json"
        pipe_path.write_text(json.dumps(pipeline_payload, indent=2), encoding="utf-8")

        if verified:
            fail_cat = "none"
        else:
            codes = [d.code for d in res.diagnostics]
            if any("TIMEOUT" in c for c in codes):
                fail_cat = "timeout"
            elif any("SYNTAX" in c or "UNSUPPORTED" in c or "MISSING_CONCLUSION" in c for c in codes):
                fail_cat = "syntax_error"
            elif "STATEMENT_MISMATCH" in codes:
                fail_cat = "statement_mismatch"
            elif "MISSING_PROOF_OBLIGATION" in codes:
                fail_cat = "missing_obligation"
            else:
                fail_cat = "tactic_or_type_failure"

        comparable = certified and (ext_preserved is True)
        rows.append(
            {
                "model": model,
                "arm": arm,
                "id": tid,
                "family": problem["family"],
                "held_out": problem["held_out"],
                "turn": turn,
                "request": {"messages": json.loads(json.dumps(messages)), "options": controls},
                "response": {k: resp[k] for k in ("prompt_eval_count", "eval_count", "wall_s", "think_fallback_used", "api_retry_used", "error")},
                "response_content_len": len(resp["content"]),
                "extraction": {"mode": mode, "lang": block, "source_len": len(code)},
                "artifacts": {
                    "response": str(resp_path.relative_to(REPO)),
                    "source": str(src_path.relative_to(REPO)),
                    "lean_emitted": str(lean_path.relative_to(REPO)) if lean_path else None,
                    "pipeline": str(pipe_path.relative_to(REPO)),
                    "stmtcheck_log": (
                        str((art_dir / f"{tid}_{arm}_attempt{turn}_stmtcheck.log").relative_to(REPO))
                        if verified and res.lean_code
                        else None
                    ),
                },
                "kernel": None,
                "statement_check": stmt,
                "morph": {
                    "status": res.status.value,
                    "semantically_certified": bool(trust.semantically_certified),
                    "equivalence_certified": bool(
                        res.statement_check and res.statement_check.equivalence_certified
                    ),
                    "diagnostic_codes": [d.code for d in res.diagnostics],
                    "external_stmt_preserved": ext_preserved,
                    "stmt_check_disagreement": bool(
                        verified and certified and ext_preserved is False
                    ),
                },
                "outcome": {
                    "verified": verified,
                    "first_pass": first_pass,
                    "certified_statement": certified,
                    "comparable_certified": comparable,
                    "stmt_preserved_external": ext_preserved,
                    "failure_category": fail_cat,
                },
                "compile_s": comp_s,
                "host": host,
            }
        )
        if verified or turn >= max_repairs:
            break
        payload = res.to_dict()
        payload["local_repair_requests"] = [r.to_dict() for r in build_local_repair_requests(res)]
        for d in payload.get("diagnostics", []):
            d["lean_message"] = None
        messages = messages + [
            {"role": "assistant", "content": resp["content"]},
            {
                "role": "user",
                "content": (
                    f"Your MORPH {frontend} proof did not verify. Fix ONLY the reported issue and "
                    f"return ONLY a ```{block} ... ``` code block:\n\n" + format_human_explanation(payload)
                ),
            },
        ]
    return rows


# ---------------------------------------------------------------- aggregation

def aggregate_cells(rows: list[dict[str, Any]]) -> list[dict[str, Any]]:
    cells: dict[tuple[str, str, str], dict[str, Any]] = {}
    for r in rows:
        key = (r["model"], r["arm"], r["id"])
        cell = cells.setdefault(
            key,
            {
                "model": r["model"],
                "arm": r["arm"],
                "id": r["id"],
                "family": r["family"],
                "held_out": r["held_out"],
                "attempts": 0,
                "first_pass": False,
                "verified": False,
                "certified_statement": False,
                "comparable_certified": False,
                "stmt_preserved_external": None,
                "input_tokens": 0,
                "output_tokens": 0,
                "total_tokens": 0,
                "inference_s": 0.0,
                "compile_s": 0.0,
                "repairs_sent": 0,
                "think_fallback_used": False,
                "api_retry_used": False,
                "api_error": False,
                "final_failure_category": None,
                "stmt_check_disagreement": False,
            },
        )
        cell["attempts"] += 1
        o = r["outcome"]
        cell["first_pass"] |= bool(o["first_pass"])
        cell["verified"] |= bool(o["verified"])
        cell["certified_statement"] |= bool(o["certified_statement"])
        cell["comparable_certified"] |= bool(o["comparable_certified"])
        if o["stmt_preserved_external"] is not None:
            cell["stmt_preserved_external"] = bool(o["stmt_preserved_external"])
        resp = r["response"]
        cell["input_tokens"] += int(resp["prompt_eval_count"])
        cell["output_tokens"] += int(resp["eval_count"])
        cell["total_tokens"] += int(resp["prompt_eval_count"]) + int(resp["eval_count"])
        cell["inference_s"] += float(resp["wall_s"])
        cell["compile_s"] += float(r.get("compile_s") or (r.get("kernel") or {}).get("compile_s") or 0.0)
        cell["think_fallback_used"] |= bool(resp["think_fallback_used"])
        cell["api_retry_used"] |= bool(resp["api_retry_used"])
        cell["api_error"] |= bool(resp["error"])
        if not o["verified"]:
            cell["final_failure_category"] = o["failure_category"]
        if (r.get("morph") or {}).get("stmt_check_disagreement"):
            cell["stmt_check_disagreement"] = True
    for cell in cells.values():
        cell["inference_s"] = round(cell["inference_s"], 3)
        cell["compile_s"] = round(cell["compile_s"], 3)
    return [cells[k] for k in sorted(cells)]


def summarize(run_id: str, stage: str, cells: list[dict[str, Any]], gate: dict[str, Any] | None) -> dict[str, Any]:
    models = MODEL_ORDER
    arms = RUNNABLE_ARMS
    per: dict[str, dict[str, dict[str, Any]]] = {}
    for model in models:
        per[model] = {}
        for arm in arms:
            rows = [c for c in cells if c["model"] == model and c["arm"] == arm]
            n = len(rows)
            def rate(field: str) -> dict[str, Any]:
                k = sum(1 for r in rows if r[field])
                return {"k": k, "n": n, "pct": round(100.0 * k / n, 1) if n else 0.0,
                        "ci95": [round(100.0 * x, 1) for x in wilson_ci_95(k, n)] if n else [0.0, 0.0]}
            fails: dict[str, int] = {}
            for r in rows:
                fc = r["final_failure_category"]
                if fc:
                    fails[fc] = fails.get(fc, 0) + 1
            per[model][arm] = {
                **{f: rate(f) for f in ("first_pass", "verified", "certified_statement", "comparable_certified")},
                "stmt_preserved_external_k": sum(1 for r in rows if r["stmt_preserved_external"] is True),
                "stmt_check_disagreements": sum(1 for r in rows if r["stmt_check_disagreement"]),
                "total_tokens": sum(r["total_tokens"] for r in rows),
                "input_tokens": sum(r["input_tokens"] for r in rows),
                "output_tokens": sum(r["output_tokens"] for r in rows),
                "inference_s": round(sum(r["inference_s"] for r in rows), 2),
                "compile_s": round(sum(r["compile_s"] for r in rows), 2),
                "repairs_sent": sum(r["repairs_sent"] for r in rows),
                "think_fallback": sum(1 for r in rows if r["think_fallback_used"]),
                "api_retry": sum(1 for r in rows if r["api_retry_used"]),
                "api_errors": sum(1 for r in rows if r["api_error"]),
                "failure_categories": fails,
            }
    paired: dict[str, dict[str, Any]] = {}
    for model in models:
        by_arm_id = {(c["arm"], c["id"]): c for c in cells if c["model"] == model}
        ids = sorted({k[1] for k in by_arm_id})
        def disc(arm_x: str, arm_y: str) -> dict[str, Any]:
            x_only = sum(1 for i in ids if by_arm_id[(arm_x, i)]["verified"] and not by_arm_id[(arm_y, i)]["verified"])
            y_only = sum(1 for i in ids if by_arm_id[(arm_y, i)]["verified"] and not by_arm_id[(arm_x, i)]["verified"])
            return {"x_only": x_only, "y_only": y_only, "mcnemar_p": mcnemar_exact_p(x_only, y_only)}
        paired[model] = {
            "C_vs_A": disc("C_morph_python", "A_direct_lean"),
            "E_vs_A": disc("E_morph_discourse", "A_direct_lean"),
            "C_vs_B": disc("C_morph_python", "B_assisted_lean"),
            "E_vs_C": disc("E_morph_discourse", "C_morph_python"),
        }
    scaling: dict[str, Any] = {"morph_benefit_pp": {}, "notes": []}
    for model in models:
        a = per[model]["A_direct_lean"]["verified"]
        b = per[model]["B_assisted_lean"]["verified"]
        c = per[model]["C_morph_python"]["verified"]
        e = per[model]["E_morph_discourse"]["verified"]
        scaling["morph_benefit_pp"][model] = {
            "C_minus_A": round(c["pct"] - a["pct"], 1),
            "E_minus_A": round(e["pct"] - a["pct"], 1),
            "C_minus_B": round(c["pct"] - b["pct"], 1),
            "E_minus_B": round(e["pct"] - b["pct"], 1),
        }
    order = ["qwen3.5:4b", "llama3.1:8b", "qwen3.5:9b"]
    benefits = [scaling["morph_benefit_pp"][m]["C_minus_A"] for m in order if m in scaling["morph_benefit_pp"]]
    scaling["notes"].append(
        "Scaling hypothesis (MORPH benefit increases as capacity decreases) is tested, not assumed: "
        f"C_minus_A by capacity order {' < '.join(order)} = {benefits}. Small-n pilot; no superiority claim."
    )
    return {
        "run_id": run_id,
        "stage": stage,
        "generated_utc": utc_now(),
        "per_model_arm": per,
        "paired": paired,
        "scaling": scaling,
        "gate": gate,
    }


def evaluate_gate(rows: list[dict[str, Any]], models: list[str], problems: list[dict[str, Any]], arms: list[str]) -> dict[str, Any]:
    expected = {(m, a, p["id"]) for m in models for a in arms for p in problems}
    present = {(r["model"], r["arm"], r["id"]) for r in rows}
    missing = sorted(expected - present)
    api_errors = [f"{r['model']}/{r['arm']}/{r['id']}: {r['response']['error']}" for r in rows if r["response"]["error"]]
    unverified_nonempty = [
        f"{r['model']}/{r['arm']}/{r['id']}"
        for r in rows
        if r["extraction"]["source_len"] > 0 and r["response"]["error"] is None
        and not r["outcome"]["verified"]
        and r["outcome"]["failure_category"] is None
    ]
    passed = not missing and not api_errors and not unverified_nonempty
    return {
        "expected_cells": len(expected),
        "present_cells": len(present),
        "missing_cells": missing,
        "api_errors": api_errors,
        "unclassified_failures": unverified_nonempty,
        "passed": passed,
        "criteria": "every (model, arm, problem) cell present; zero API errors; every nonempty artifact classified",
    }


# ---------------------------------------------------------------- main

def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--stage", choices=["pilot", "full"], required=True)
    ap.add_argument("--models", nargs="*", default=MODEL_ORDER)
    ap.add_argument("--dry-run", action="store_true", help="plan only; no inference")
    args = ap.parse_args()

    suite = json.loads(SUITE_PATH.read_text(encoding="utf-8"))
    statements_doc = json.loads(STATEMENTS_PATH.read_text(encoding="utf-8"))
    statements = statements_doc["statements"]
    models_json = json.loads(MODELS_PATH.read_text(encoding="utf-8"))
    by_tag = {m["tag"]: m for m in models_json["models"]}

    problems = suite["problems"]
    if args.stage == "pilot":
        by_pid = {p["id"]: p for p in problems}
        problems = [by_pid[i] for i in PILOT_IDS]
    run_id = f"baseline_{args.stage}"
    run_dir = RUNS_ROOT / run_id
    if run_dir.exists() and not args.dry_run:
        stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
        kind = "completed" if (run_dir / "COMPLETED").exists() else "incomplete"
        prev_id = f"{run_id}_{kind}_{stamp}"
        run_dir.rename(RUNS_ROOT / prev_id)
        print(f"[{run_id}] prior {kind} run preserved at {prev_id}", flush=True)
        if ROUND7_MANIFEST.exists():
            prior_manifest = json.loads(ROUND7_MANIFEST.read_text(encoding="utf-8"))
            for entry in prior_manifest.get("suite_v1_runs", []):
                if entry.get("run_id") == run_id:
                    entry["run_id"] = prev_id
                    entry["superseded_by"] = run_id
                    for key in ("records", "cells", "summary", "provenance", "gate"):
                        if entry.get(key):
                            entry[key] = entry[key].replace(f"runs/{run_id}/", f"runs/{prev_id}/")
            ROUND7_MANIFEST.write_text(json.dumps(prior_manifest, indent=2) + "\n", encoding="utf-8")
    art_dir = run_dir / "artifacts"
    if not args.dry_run:
        art_dir.mkdir(parents=True, exist_ok=True)

    harness_commit = assert_compiler_frozen()
    suite_digest = shasum256(SUITE_PATH)
    statements_digest = shasum256(STATEMENTS_PATH)

    arms_spec = suite["arms"]
    for arm in RUNNABLE_ARMS:
        assert arms_spec[arm]["status"] == "runnable", f"arm {arm} not runnable"
    pending = {a: s.get("blocker") for a, s in arms_spec.items() if s.get("status") != "runnable"}

    controls = suite["controls"]
    forbidden = tuple(controls["leak_guard"]["forbidden_tokens"])

    compiler = MorphCompiler(REPO, profile="lean-mathlib")
    workspace = compiler.env_info.workspace_dir

    provenance: dict[str, Any] = {
        "run_id": run_id,
        "stage": args.stage,
        "started_utc": utc_now(),
        "suite": {"path": str(SUITE_PATH.relative_to(REPO)), "digest": suite_digest, "suite_id": suite["suite_id"]},
        "statements": {"path": str(STATEMENTS_PATH.relative_to(REPO)), "digest": statements_digest},
        "compiler_commit": FROZEN_COMPILER_COMMIT,
        "harness_commit": harness_commit,
        "compiler_frozen_assertion": "src/, src/lean/, tests/ identical to frozen commit at startup",
        "host": {
            "platform": platform.platform(),
            "python": sys.version.split()[0],
            "memory_at_start": memory_snapshot(),
            "ollama_ps_at_start": ollama_ps(),
        },
        "models": [],
        "controls": controls,
        "pending_arms": pending,
        "protocol_interpretations": [
            "Leak guard (zero-Lean-knowledge) is enforced on MORPH frontend arms C/E; direct arms A/B contain Lean/Mathlib content BY DEFINITION (arm B's frozen retrieval hints include Mathlib names). Recorded per arm, never hidden.",
            "Direct-arm repair feedback uses the frozen suite template verbatim (no hint reminder), which differs from the ad-hoc Round 3/6 harnesses; Suite v1 is self-consistent.",
            "Independent statement-equivalence checker (reference_statements_v1.json) applied to ALL arms; frozen-suite certified_statement criterion retained unchanged for comparability; comparable_certified is the uniform cross-arm criterion.",
            "Anonymous examples are checked in two stages: reconstruct the example under a name (re-running its proof), then kernel defeq-check the reconstruction against each frozen canonical/variant.",
            "T35-T40 TeX statements are untyped; Nat/Int/Rat/Real canonicalizations are enumerated as frozen variants and the matched variant is recorded.",
        ],
        "resource_policy": "Models run sequentially; the resident 35B development model is never unloaded or interrupted; memory and ollama ps snapshots recorded per attempt.",
    }
    for tag in args.models:
        info = by_tag.get(tag, {})
        entry = {
            "tag": tag,
            "role": info.get("role"),
            "digest": info.get("digest"),
            "config_digest": info.get("config_digest"),
            "architecture": info.get("architecture"),
            "parameters_total_b": info.get("parameters_total_b"),
            "quantization": info.get("quantization"),
            "declared_context_length": info.get("declared_context_length"),
            "inference_backend": info.get("inference_backend"),
            "effective_context_length": None,
            "ollama_list_id": None,
        }
        try:
            proc = subprocess.run(["ollama", "list"], capture_output=True, text=True, timeout=10)
            for line in proc.stdout.splitlines():
                if line.startswith(tag + " "):
                    entry["ollama_list_id"] = line.split()[1]
        except Exception:  # noqa: BLE001
            pass
        provenance["models"].append(entry)

    if not args.dry_run:
        (run_dir / "provenance.json").write_text(json.dumps(provenance, indent=2), encoding="utf-8")
    print(f"[{run_id}] workspace={workspace}", flush=True)
    print(f"[{run_id}] compiler={FROZEN_COMPILER_COMMIT[:7]} harness={harness_commit[:7]}", flush=True)
    print(f"[{run_id}] suite={suite_digest[:20]} statements={statements_digest[:20]}", flush=True)

    if args.dry_run:
        n = len(problems) * len(args.models) * len(RUNNABLE_ARMS)
        print(f"[{run_id}] DRY RUN: {len(problems)} problems x {len(args.models)} models x {len(RUNNABLE_ARMS)} arms = {n} cells", flush=True)
        return 0

    all_rows: list[dict[str, Any]] = []
    t_start = time.perf_counter()
    for model in args.models:
        model_dir = art_dir / model.replace(":", "_")
        model_dir.mkdir(parents=True, exist_ok=True)
        astart = astop_summary()
        print(f"[{run_id}] === model {model} (astop: {astart[:120]})", flush=True)
        probe_err = probe_model(model, controls)
        if probe_err is not None:
            (run_dir / "PROBE_FAILED.json").write_text(
                json.dumps({"model": model, "error": probe_err, "utc": utc_now()}, indent=2),
                encoding="utf-8")
            print(f"[{run_id}] PROBE FAILED for {model}: {probe_err} — aborting before any cells for this model", flush=True)
            return 2
        first_of_model = True
        for problem in problems:
            tid = problem["id"]
            for arm in RUNNABLE_ARMS:
                spec = arms_spec[arm]
                messages = build_messages(arm, spec, problem)
                guard = leak_guard_check(arm, messages, forbidden)
                try:
                    if arm in DIRECT_ARMS:
                        rows = run_direct_arm(model, arm, spec, problem, messages, controls, statements, workspace, model_dir)
                    else:
                        rows = run_morph_arm(model, arm, spec, problem, messages, controls, statements, workspace, model_dir, compiler)
                except Exception as exc:  # noqa: BLE001
                    rows = [{
                        "model": model, "arm": arm, "id": tid, "family": problem["family"],
                        "held_out": problem["held_out"], "turn": 0,
                        "request": {"messages": json.loads(json.dumps(messages)), "options": controls},
                        "response": {"prompt_eval_count": 0, "eval_count": 0, "wall_s": 0.0,
                                     "think_fallback_used": False, "api_retry_used": False,
                                     "error": f"INFRA_ERROR {type(exc).__name__}: {exc}"},
                        "response_content_len": 0,
                        "extraction": {"mode": "infra_error", "lang": ARM_BLOCK_LANG[arm], "source_len": 0},
                        "artifacts": {}, "kernel": None, "statement_check": {"checked": False},
                        "morph": None,
                        "outcome": {"verified": False, "first_pass": False, "certified_statement": False,
                                    "comparable_certified": False, "stmt_preserved_external": None,
                                    "failure_category": "infra_error"},
                        "host": {"memory": memory_snapshot(), "ollama_ps": ollama_ps()},
                    }]
                    (model_dir / f"{tid}_{arm}_INFRA_ERROR.txt").write_text(repr(exc), encoding="utf-8")
                for r in rows:
                    r["run_id"] = run_id
                    r["leak_guard"] = guard
                all_rows.extend(rows)
                with (run_dir / "rows.jsonl").open("a", encoding="utf-8") as fh:
                    for r in rows:
                        fh.write(json.dumps(r, ensure_ascii=False) + "\n")
                last = rows[-1]["outcome"] if rows else {}
                print(
                    f"[{run_id}] {model} {arm} {tid}: verified={last.get('verified')} "
                    f"cert={last.get('certified_statement')} ext_stmt={last.get('stmt_preserved_external')} "
                    f"cat={last.get('failure_category')}",
                    flush=True,
                )
            if first_of_model:
                ps = [m for m in ollama_ps() if m.get("name") == model]
                if ps:
                    for entry in provenance["models"]:
                        if entry["tag"] == model:
                            entry["effective_context_length"] = ps[0].get("context_length")
                first_of_model = False
        aend = astop_summary()
        print(f"[{run_id}] === model {model} done (astop: {aend[:120]})", flush=True)

    provenance["finished_utc"] = utc_now()
    provenance["wall_total_s"] = round(time.perf_counter() - t_start, 1)
    (run_dir / "provenance.json").write_text(json.dumps(provenance, indent=2), encoding="utf-8")

    with (run_dir / "rows.jsonl").open("w", encoding="utf-8") as fh:
        for r in all_rows:
            fh.write(json.dumps(r, ensure_ascii=False) + "\n")
    cells = aggregate_cells(all_rows)
    with (run_dir / "cells.jsonl").open("w", encoding="utf-8") as fh:
        for c in cells:
            fh.write(json.dumps(c, ensure_ascii=False) + "\n")

    gate = evaluate_gate(all_rows, args.models, problems, RUNNABLE_ARMS) if args.stage == "pilot" else None
    if gate is not None:
        (run_dir / "gate.json").write_text(json.dumps(gate, indent=2), encoding="utf-8")
        print(f"[{run_id}] GATE passed={gate['passed']} missing={len(gate['missing_cells'])} "
              f"api_errors={len(gate['api_errors'])} unclassified={len(gate['unclassified_failures'])}", flush=True)

    summary = summarize(run_id, args.stage, cells, gate)
    (run_dir / "summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    (run_dir / "COMPLETED").write_text(utc_now() + "\n", encoding="utf-8")

    # Register the run in the round07 manifest (record-keeping only; no hand numbers).
    manifest = json.loads(ROUND7_MANIFEST.read_text(encoding="utf-8"))
    runs = manifest.get("suite_v1_runs", [])
    runs = [r for r in runs if r.get("run_id") != run_id]
    runs.append(
        {
            "run_id": run_id,
            "stage": args.stage,
            "suite_id": suite["suite_id"],
            "suite_digest": suite_digest,
            "statements_digest": statements_digest,
            "compiler_commit": FROZEN_COMPILER_COMMIT,
            "harness_commit": harness_commit,
            "models": args.models,
            "problems_n": len(problems),
            "problem_ids": [p["id"] for p in problems],
            "arms": RUNNABLE_ARMS,
            "pending_arms": sorted(pending),
            "utc": provenance["started_utc"],
            "wall_total_s": provenance["wall_total_s"],
            "records": str((run_dir / "rows.jsonl").relative_to(REPO)),
            "cells": str((run_dir / "cells.jsonl").relative_to(REPO)),
            "summary": str((run_dir / "summary.json").relative_to(REPO)),
            "provenance": str((run_dir / "provenance.json").relative_to(REPO)),
            "gate": str((run_dir / "gate.json").relative_to(REPO)) if gate else None,
            "gate_passed": gate["passed"] if gate else None,
        }
    )
    manifest["suite_v1_runs"] = runs
    ROUND7_MANIFEST.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(f"[{run_id}] DONE rows={len(all_rows)} cells={len(cells)} wall={provenance['wall_total_s']}s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
