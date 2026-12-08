#!/usr/bin/env python3
"""MORPH Round 7 frozen-baseline preflight (no benchmark inference).

1. Validates every frozen canonical statement (and enumerated variants) by
   compiling standard Mathlib proofs in the lean-mathlib workspace.
2. Unit-tests the independent statement-equivalence checker: preserved,
   mutated, implicit-binder, numeric-variant, sorry, and anonymous-example
   cases (including the two-stage mutated-example trap).
3. Deterministic MORPH pipeline smoke test (known-good fixture -> PROVED).
4. Optional per-model API smoke (--api): one tiny chat request per model.

Exit code 0 iff all checks pass.
"""

from __future__ import annotations

import json
import subprocess
import sys
import time
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO))
sys.path.insert(0, str(REPO / "benchmarks"))
sys.path.insert(0, str(REPO / "benchmarks" / "scripts"))

from run_frozen_baseline import (  # noqa: E402
    STATEMENTS_PATH,
    extract_code,
    independent_audit,
    run_lean,
    statement_check,
)

# Tactics that reference introduced binders in their arguments (nlinarith hints)
# elaborate those arguments BEFORE `intros` runs, so binder-introducing proofs
# must use explicit `intro x ...` lines rather than a one-liner `intros; tac`.
SUITE_PROOFS = {
    "T01": "by intros; ring", "T02": "by intros; ring", "T03": "by intros; ring",
    "T04": "by intros; ring", "T05": "by intros; ring", "T06": "by intros; ring",
    "T07": "by intros; positivity",
    "T08": "by\n  intro a b\n  nlinarith [sq_nonneg (a - b)]",
    "T09": "by\n  intro a b\n  nlinarith [sq_nonneg (a - b)]",
    "T10": "by intros; positivity",
    "T11": "by\n  intro a b\n  nlinarith [sq_nonneg (a - b)]",
    "T12": "by\n  intro a b c\n  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]",
    "T13": "by intros a b c hab hbc; exact le_trans hab hbc",
    "T14": "by intros a b hb; field_simp",
    "T15": "by intros a ha; field_simp",
    "T16": "by intros a b c hc; field_simp",
    "T17": "by intros a b hb; field_simp",
    "T18": "by intros; linarith",
    "T19": "by intros; omega", "T20": "by intros; omega", "T21": "by intros; omega",
    "T22": "by intros; omega", "T23": "by intros; omega", "T24": "by intros; omega",
    "T25": "by intro x; exact ⟨-x, by omega⟩", "T26": "by intro x; exact ⟨x + 1, rfl⟩",
    "T27": "by intro n; exact ⟨2 * n, rfl⟩", "T28": "by intro x; exact ⟨5 - x, by omega⟩",
    "T29": "by intro x; exact ⟨-x, by ring⟩",
    "T30": "by intros; tauto", "T31": "by intros; tauto", "T32": "by intros; tauto",
    "T33": "by intros; tauto", "T34": "by intros; tauto",
    "T35": "by norm_num", "T36": "by norm_num", "T37": "by norm_num",
    "T38": "by norm_num", "T39": "by norm_num", "T40": "by norm_num",
}

CHECKER_CASES = [
    # (name, lean source, problem id, expected_preserved)
    (
        "preserved_named",
        "import Mathlib\n\ntheorem chk (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring\n",
        "T01",
        True,
    ),
    (
        "mutation_detected",
        "import Mathlib\n\ntheorem chk (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by ring\n",
        "T01",
        False,
    ),
    (
        "implicit_binder_variant",
        "import Mathlib\n\ntheorem chk {P Q : Prop} : (P ∧ Q) → (Q ∧ P) := by tauto\n",
        "T30",
        True,
    ),
    (
        "numeric_variant_real",
        "import Mathlib\n\ntheorem chk : (3 : ℝ) ^ 2 + (4 : ℝ) ^ 2 = (5 : ℝ) ^ 2 := by norm_num\n",
        "T35",
        True,
    ),
    (
        "sorry_rejected",
        "import Mathlib\n\ntheorem chk (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by sorry\n",
        "T01",
        False,
    ),
    (
        "example_preserved",
        "import Mathlib\n\nexample (n : ℤ) : n < n + 1 := by omega\n",
        "T20",
        True,
    ),
    (
        "example_mutation_trap",
        "import Mathlib\n\nexample (n : ℤ) : n < n + 2 := by omega\n",
        "T20",
        False,
    ),
    (
        "namespace_qualified",
        "import Mathlib\n\nnamespace Demo\n\ntheorem chk (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring\n\nend Demo\n",
        "T01",
        True,
    ),
]


def main() -> int:
    from src.morph.pipeline import MorphCompiler
    from src.morph.diagnostics import ProofStatus

    statements = json.loads(STATEMENTS_PATH.read_text(encoding="utf-8"))["statements"]
    compiler = MorphCompiler(REPO, profile="lean-mathlib")
    workspace = compiler.env_info.workspace_dir
    print(f"workspace: {workspace}", flush=True)
    failures: list[str] = []

    # 1. Canonical statements + variants are true and compile.
    variants_file = ["import Mathlib\n"]
    for tid, entry in statements.items():
        for vi, variant in enumerate([entry["primary"], *entry.get("variants", [])]):
            name = f"preflight_{tid.lower()}_v{vi}"
            proof = SUITE_PROOFS[tid]
            variants_file.append(f"theorem {name} : {variant} := {proof}\n")
    code = "".join(variants_file) + "\n#print axioms preflight_t01_v0\n"
    t0 = time.perf_counter()
    rc, out, dt = run_lean(code, workspace, 600)
    print(f"[1] all-statement compile rc={rc} dt={dt}s", flush=True)
    if rc != 0:
        diag = [ln.strip() for ln in out.splitlines() if ": error" in ln]
        failures.append(
            f"statement compile failed: {len(diag)} positioned diagnostics; "
            + " ;; ".join(diag[:30])
        )
    else:
        audit = independent_audit(code, "preflight_t01_v0", out)
        if not audit["clean"]:
            failures.append(f"statement audit not clean: {audit}")
        else:
            print(f"[1] ok: 40 canonicals + variants compile, audit clean", flush=True)

    # 2. Checker unit cases.
    for name, src, tid, expected in CHECKER_CASES:
        t0 = time.perf_counter()
        if name == "sorry_rejected":
            # sorry must be rejected at the kernel-accept/audit level; the checker
            # itself must not preserve it either.
            rc, out, _ = run_lean(src + "\n#print axioms chk\n", workspace, 120)
            audit = independent_audit(src, "chk", out)
            ok = (not audit["clean"]) and ("sorry" in audit["forbidden_tokens"] or "sorryAx" in audit["forbidden_axioms"])
            res = statement_check(src, workspace, statements[tid], 120)
            ok = ok and not res["preserved"]
        else:
            res = statement_check(src, workspace, statements[tid], 120)
            ok = res["preserved"] == expected
        status = "ok" if ok else "FAIL"
        print(f"[2] {name}: {status} (preserved={res.get('preserved')}, expected={expected})", flush=True)
        if not ok:
            failures.append(f"checker case {name}: {json.dumps(res)[:500]}")

    # 3. Deterministic MORPH pipeline smoke (Round 1 fixture A: T02 theorem).
    from benchmarks.suite import POSITIVE_BENCHMARKS  # type: ignore

    case = POSITIVE_BENCHMARKS[0]
    t0 = time.perf_counter()
    res = compiler.compile_and_verify(
        proof_source=case.python_proof,
        proof_frontend="python",
        proof_filename="preflight_A.py",
        statement_source=case.tex_statement,
        statement_frontend="tex",
        statement_filename="preflight_A.tex",
        verify=True,
    )
    proved = res.status == ProofStatus.PROVED
    certified = proved and res.trust_stages.semantically_certified and bool(
        res.statement_check and res.statement_check.equivalence_certified
    )
    print(f"[3] morph smoke: status={res.status.value} certified={certified} dt={round(time.perf_counter()-t0,1)}s", flush=True)
    if not certified:
        failures.append(f"morph smoke not certified: {[d.code for d in res.diagnostics]}")

    # 3b. extract_code sanity.
    txt = "prose\n```lean\ntheorem x : True := trivial\n```\n"
    code2, mode = extract_code(txt, "lean")
    if mode != "tagged" or "trivial" not in code2:
        failures.append("extract_code tagged-block sanity failed")
    else:
        print("[3b] extract_code ok", flush=True)

    # 4. Optional API smoke.
    if "--api" in sys.argv:
        from run_frozen_baseline import chat

        for model in ["llama3.1:8b", "qwen3.5:9b", "qwen3.5:4b"]:
            r = chat(model, [{"role": "user", "content": "Reply with exactly: OK"}],
                     {"temperature": 0.1, "seed": 42, "num_predict": 16, "think": False,
                      "request_timeout_s": 120})
            ok = r["error"] is None and len(r["content"].strip()) > 0
            print(f"[4] api smoke {model}: ok={ok} think_fallback={r['think_fallback_used']} "
                  f"content={r['content'][:40]!r} err={r['error']}", flush=True)
            if not ok:
                failures.append(f"api smoke {model}: {r['error']}")

    if failures:
        print(f"\nPREFLIGHT FAILED ({len(failures)}):", flush=True)
        for f in failures:
            print(f"  - {f}", flush=True)
        return 1
    print("\nPREFLIGHT PASSED", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
