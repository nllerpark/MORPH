#!/usr/bin/env python3
"""Controlled A/B performance & equivalence benchmark:
Frozen baseline 90855e16dd7094e8474bd6e901d8a70e5af5c306 vs current hardened
`src/morph/reverse/kernel_certificate.py`.

Features:
- Never runs `git checkout` or mutates the working tree.
- Builds two identical temporary `src` overlays differing ONLY in
  `src/morph/reverse/kernel_certificate.py` (baseline A vs current B).
- Runs each trial in an isolated fresh Python subprocess (cold cache, clean RSS).
- Alternates A/B execution order (A, B, B, A, ...), with warmups in timing trials.
- Separates uninstrumented timing trials (no tracemalloc) from memory trials
  (tracemalloc peak + ru_maxrss).
- Measures renderer-only (real saved proof DAGs, synthetic strata, bounded
  adversarial cases) AND end-to-end `reconstruct_and_kernel_check` separately.
- Compares exact UTF-8 bytes, SHA-256, `fresh[0]` counter, certificate outcomes,
  and old-only/new-only acceptances with exact reasons.
"""

from __future__ import annotations

import hashlib
import json
import math
import os
import platform
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]
BASELINE_COMMIT = "90855e16dd7094e8474bd6e901d8a70e5af5c306"
OUT_DIR = REPO_ROOT / "benchmarks" / "dag_hardening_ab"
REAL_FIXTURES_PATH = OUT_DIR / "real_proof_dags_20261219.json"
RESULTS_PATH = OUT_DIR / "results_20261219.json"


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_json(obj: Any) -> str:
    return sha256_bytes(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8"))


def percentile(values: list[float], p: float) -> float | None:
    if not values:
        return None
    s = sorted(values)
    if len(s) == 1:
        return s[0]
    k = (len(s) - 1) * (p / 100.0)
    f = math.floor(k)
    c = math.ceil(k)
    if f == c:
        return s[int(k)]
    return s[f] + (s[c] - s[f]) * (k - f)


def summarize_numeric(values: list[float]) -> dict[str, Any]:
    if not values:
        return {"n": 0, "median": None, "p95": None, "min": None, "max": None}
    return {
        "n": len(values),
        "median": round(statistics.median(values), 6),
        "p95": round(percentile(values, 95.0) or 0.0, 6),
        "min": round(min(values), 6),
        "max": round(max(values), 6),
    }


def collect_environment(baseline_bytes: bytes, candidate_bytes: bytes, workspace: Path | None) -> dict[str, Any]:
    head_sha = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=REPO_ROOT, text=True).strip()
    lean_tc = (REPO_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    cpu_brand = platform.processor()
    try:
        cpu_brand = subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip()
    except Exception:
        pass
    ws_tc = None
    mathlib_commit = None
    if workspace is not None:
        tc_path = workspace / "lean-toolchain"
        if tc_path.is_file():
            ws_tc = tc_path.read_text(encoding="utf-8").strip()
        manifest = workspace / "lake-manifest.json"
        if manifest.is_file():
            try:
                m = json.loads(manifest.read_text(encoding="utf-8"))
                for pkg in m.get("packages", []):
                    if pkg.get("name") == "mathlib":
                        mathlib_commit = pkg.get("rev")
            except Exception:
                pass
    return {
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "platform": platform.platform(),
        "machine": platform.machine(),
        "cpu": cpu_brand,
        "cpu_count": os.cpu_count(),
        "python_version": sys.version.split()[0],
        "repo_head": head_sha,
        "baseline_commit": BASELINE_COMMIT,
        "baseline_kernel_certificate_sha256": sha256_bytes(baseline_bytes),
        "candidate_kernel_certificate_sha256": sha256_bytes(candidate_bytes),
        "repo_lean_toolchain": lean_tc,
        "mathlib_workspace": str(workspace) if workspace else None,
        "mathlib_workspace_toolchain": ws_tc,
        "mathlib_commit": mathlib_commit,
    }


def build_overlays(tmp_root: Path, baseline_bytes: bytes, candidate_bytes: bytes) -> tuple[Path, Path]:
    src_orig = REPO_ROOT / "src"
    overlay_a = tmp_root / "overlay_A"
    overlay_b = tmp_root / "overlay_B"
    for dst, kc_bytes in ((overlay_a, baseline_bytes), (overlay_b, candidate_bytes)):
        shutil.copytree(
            src_orig,
            dst / "src",
            ignore=shutil.ignore_patterns("__pycache__", "*.pyc", "lean"),
        )
        (dst / "src" / "morph" / "reverse" / "kernel_certificate.py").write_bytes(kc_bytes)
    return overlay_a, overlay_b


def extract_real_mathlib_fixtures(workspace: Path) -> tuple[Path, list[dict[str, Any]]]:
    """Compile a pinned Mathlib fixture file and extract real proof DAGs."""
    sys.path.insert(0, str(REPO_ROOT / "src"))
    from morph.env_config import PROFILE_MATHLIB
    from morph.reverse.lean_environment import extract_declarations

    source_root = workspace / "src"
    source_root.mkdir(exist_ok=True)
    module_name = "MorphDagBenchFixture20261219"
    module_dir = source_root / module_name
    module_dir.mkdir(exist_ok=True)
    source_file = module_dir / "RealProofDags.lean"
    source = (
        "import Mathlib.LinearAlgebra.TensorProduct.Basic\n"
        "import Mathlib.SetTheory.Cardinal.Finite\n"
        "import Mathlib.Tactic.Ring\n"
        "import Mathlib.Tactic.Linarith\n"
        "open scoped TensorProduct\n"
        f"namespace {module_name}\n"
        "theorem generic_replay (n : Nat) : n = n := rfl\n"
        "theorem tensor_add_replay {R M N : Type} [CommSemiring R] [AddCommMonoid M] "
        "[AddCommMonoid N] [Module R M] [Module R N] (m₁ m₂ : M) (n : N) :\n"
        "    (m₁ + m₂) ⊗ₜ[R] n = m₁ ⊗ₜ[R] n + m₂ ⊗ₜ[R] n :=\n"
        "  TensorProduct.add_tmul m₁ m₂ n\n"
        "theorem nat_card_fintype_replay {α : Type} [Fintype α] : Nat.card α = Fintype.card α :=\n"
        "  Nat.card_eq_fintype_card\n"
        "theorem ring_poly (a b : Int) : (a + b) ^ 3 = a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 := by\n"
        "  ring\n"
        "theorem linarith_chain (a b c d : Rat) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) : a + b ≤ c + d := by\n"
        "  linarith\n"
        "theorem omega_add_comm_assoc (a b c : Nat) : a + (b + c) = c + (a + b) := by\n"
        "  omega\n"
        f"end {module_name}\n"
    )
    source_file.write_text(source, encoding="utf-8")
    relative_module = source_file.relative_to(source_root).with_suffix("")
    olean = workspace / ".lake" / "build" / "lib" / "lean" / relative_module.with_suffix(".olean")
    olean.parent.mkdir(parents=True, exist_ok=True)
    built = subprocess.run(
        ["lake", "env", "lean", str(source_file), "-o", str(olean)],
        cwd=workspace,
        capture_output=True,
        text=True,
        timeout=240,
        check=False,
    )
    if built.returncode != 0:
        raise RuntimeError(f"Failed to compile real Mathlib fixture:\n{built.stdout}\n{built.stderr}")

    decls = [
        ("real_generic_rfl", f"{module_name}.generic_replay"),
        ("real_tensor_add", f"{module_name}.tensor_add_replay"),
        ("real_nat_card_fintype", f"{module_name}.nat_card_fintype_replay"),
        ("real_ring_poly", f"{module_name}.ring_poly"),
        ("real_linarith_chain", f"{module_name}.linarith_chain"),
        ("real_omega_add", f"{module_name}.omega_add_comm_assoc"),
    ]
    extracted = extract_declarations(
        [d[1] for d in decls],
        workspace,
        profile=PROFILE_MATHLIB,
        lean_source=source,
        source_file=str(source_file),
        value_depth=512,
        include_transitive_deps=True,
        proof_dag=True,
        timeout=240,
    )
    saved: list[dict[str, Any]] = []
    for (label, decl_name), item in zip(decls, extracted):
        if not item.ok or item.value_expr_dag is None:
            raise RuntimeError(f"Failed to extract DAG for {decl_name}: {item.error}")
        saved.append({
            "case_id": label,
            "stratum": "real_mathlib_proof_dag",
            "declaration": decl_name,
            "source_file": str(source_file),
            "node_count": len(item.value_expr_dag["nodes"]),
            "dag": item.value_expr_dag,
            "ctx": [],
            "kwargs": {},
            "dag_sha256": sha256_json(item.value_expr_dag),
        })
    REAL_FIXTURES_PATH.write_text(json.dumps(saved, indent=2), encoding="utf-8")
    return source_file, saved


def build_synthetic_and_adversarial_cases() -> list[dict[str, Any]]:
    cases: list[dict[str, Any]] = []

    def add(
        case_id: str,
        stratum: str,
        dag: dict[str, Any],
        *,
        ctx: list[str] | None = None,
        kwargs: dict[str, Any] | None = None,
        timing_trials: int = 7,
        mem_trials: int = 3,
        timeout_s: float = 35.0,
        special_builder: str | None = None,
    ) -> None:
        cases.append({
            "case_id": case_id,
            "stratum": stratum,
            "node_count": len(dag["nodes"]) if dag is not None else None,
            "dag": dag,
            "ctx": ctx or [],
            "kwargs": kwargs or {},
            "dag_sha256": sha256_json(dag) if dag is not None else sha256_json({"special": special_builder}),
            "timing_trials": timing_trials,
            "mem_trials": mem_trials,
            "timeout_s": timeout_s,
            "special_builder": special_builder,
        })

    # --- Synthetic normal / size / sharing / binder-depth strata ---
    # 1. Small mixed (all node kinds + binder infos + Unicode + levels)
    add(
        "syn_small_mixed",
        "synthetic_normal",
        {
            "root": 11,
            "nodes": [
                {"k": "const", "n": "Nat", "ls": []},
                {"k": "const", "n": "Eq", "ls": [{"k": "succ", "of": {"k": "zero"}}]},
                {"k": "nat", "v": 42},
                {"k": "str", "v": "hi_α"},
                {"k": "sort", "level": {"k": "max", "a": {"k": "param", "n": "u"}, "b": {"k": "zero"}}},
                {"k": "bvar", "i": 0},
                {"k": "proj", "i": 1, "e": 5},
                {"k": "app", "fn": 1, "args": [0, 2, 6]},
                {"k": "let", "ty": 0, "val": 2, "body": 7},
                {"k": "lam", "n": "x", "bi": "implicit", "dom": 0, "body": 8},
                {"k": "forall", "n": "y", "bi": "strictImplicit", "dom": 4, "body": 9},
                {"k": "lam", "n": "z", "bi": "instImplicit", "dom": 3, "body": 10},
            ],
        },
    )

    # 2. 500-node binary app tree (unshared)
    nodes_500: list[dict[str, Any]] = [
        {"k": "const", "n": "f", "ls": []},
        {"k": "const", "n": "a", "ls": []},
    ]
    for i in range(2, 500):
        left = 1 if i == 2 else i - 1
        right = 1
        nodes_500.append({"k": "app", "fn": 0, "args": [left, right]})
    add("syn_chain_app_500", "synthetic_size", {"root": 499, "nodes": nodes_500})

    # 3. 16-node closed binop diamond (below minimum_expansion, ~344 KB, valid in-budget)
    d16 = [{"k": "const", "n": "f", "ls": []}, {"k": "const", "n": "a", "ls": []}]
    for i in range(2, 16):
        d16.append({"k": "app", "fn": 0, "args": [i - 1, i - 1]})
    add("syn_closed_diamond_16", "synthetic_size", {"root": 15, "nodes": d16}, timing_trials=5, mem_trials=3)

    # 4. 60-node closed binop diamond (above minimum_expansion -> globally_shared)
    d60 = [{"k": "const", "n": "f", "ls": []}, {"k": "const", "n": "a", "ls": []}]
    for i in range(2, 60):
        d60.append({"k": "app", "fn": 0, "args": [i - 1, i - 1]})
    add("syn_closed_diamond_60_shared", "synthetic_sharing", {"root": 59, "nodes": d60})

    # 5. 25-level open bvar diamond under lam (local_shared active)
    ol25: list[dict[str, Any]] = [
        {"k": "const", "n": "f", "ls": []},
        {"k": "const", "n": "Nat", "ls": []},
        {"k": "bvar", "i": 0},
    ]
    prev = 2
    for _ in range(25):
        idx = len(ol25)
        ol25.append({"k": "app", "fn": 0, "args": [prev, prev]})
        prev = idx
    ol25.append({"k": "lam", "n": "x", "bi": "default", "dom": 1, "body": prev})
    add(
        "syn_open_diamond_25_local_shared",
        "synthetic_sharing",
        {"root": len(ol25) - 1, "nodes": ol25},
        kwargs={"share_threshold": 1, "minimum_expansion": 0},
    )

    # 6. Binder depth 100
    b100: list[dict[str, Any]] = [{"k": "const", "n": "Nat", "ls": []}, {"k": "bvar", "i": 0}]
    prev = 1
    for i in range(100):
        idx = len(b100)
        k = "lam" if i % 2 == 0 else "forall"
        b100.append({"k": k, "n": "x", "bi": "default", "dom": 0, "body": prev})
        prev = idx
    add("syn_binder_depth_100", "synthetic_binder_depth", {"root": prev, "nodes": b100})

    # 7. Binder depth 500
    b500: list[dict[str, Any]] = [{"k": "const", "n": "Nat", "ls": []}, {"k": "bvar", "i": 0}]
    prev = 1
    for i in range(500):
        idx = len(b500)
        b500.append({"k": "lam", "n": "x", "bi": "default", "dom": 0, "body": prev})
        prev = idx
    add("syn_binder_depth_500", "synthetic_binder_depth", {"root": prev, "nodes": b500})

    # 8. Wide app (500 args)
    w500 = [{"k": "const", "n": "f", "ls": []}, {"k": "const", "n": "a", "ls": []}]
    w500.append({"k": "app", "fn": 0, "args": [1] * 500})
    add("syn_wide_app_500", "synthetic_size", {"root": 2, "nodes": w500})

    # --- Bounded adversarial strata ---
    # 9. 18-node closed binop diamond (~1.38 MB, fits in 10 MB cap -> tests visible_nodes regression!)
    d18 = [{"k": "const", "n": "f", "ls": []}, {"k": "const", "n": "a", "ls": []}]
    for i in range(2, 18):
        d18.append({"k": "app", "fn": 0, "args": [i - 1, i - 1]})
    add("adv_binop_diamond_18_in_budget", "adversarial_bounded", {"root": 17, "nodes": d18}, timing_trials=3, mem_trials=3, timeout_s=35.0)

    # 10. 22-node closed binop diamond (22,020,083 B > 10 MB cap -> reproduced 21 MiB case!)
    d22 = [{"k": "const", "n": "f", "ls": []}, {"k": "const", "n": "a", "ls": []}]
    for i in range(2, 22):
        d22.append({"k": "app", "fn": 0, "args": [i - 1, i - 1]})
    add("adv_binop_diamond_22_10mb", "adversarial_bounded", {"root": 21, "nodes": d22}, timing_trials=3, mem_trials=3, timeout_s=35.0)

    # 11. 22-node open bvar self-application diamond (> 10 MB cap)
    s22 = [{"k": "bvar", "i": 0}]
    for i in range(1, 22):
        s22.append({"k": "app", "fn": i - 1, "args": [i - 1]})
    add("adv_open_selfapp_22_10mb", "adversarial_bounded", {"root": 21, "nodes": s22}, ctx=["outer_a"], timing_trials=3, mem_trials=3, timeout_s=35.0)

    # 12. 25-level open lam-barrier diamond (sharing active, blocked by distinct lams)
    lb25: list[dict[str, Any]] = [
        {"k": "const", "n": "f", "ls": []},
        {"k": "const", "n": "Nat", "ls": []},
        {"k": "bvar", "i": 26},
    ]
    prev = 2
    for _ in range(25):
        la = len(lb25)
        lb25.append({"k": "lam", "n": "x", "bi": "default", "dom": 1, "body": prev})
        lb = len(lb25)
        lb25.append({"k": "lam", "n": "y", "bi": "default", "dom": 1, "body": prev})
        ap = len(lb25)
        lb25.append({"k": "app", "fn": 0, "args": [la, lb]})
        prev = ap
    add(
        "adv_open_lam_barrier_25",
        "adversarial_bounded",
        {"root": prev, "nodes": lb25},
        ctx=[f"outer_{i}" for i in range(27)],
        kwargs={"max_emitted_bytes": 50_000},
        timing_trials=3,
        mem_trials=3,
        timeout_s=15.0,
    )

    # 13. 1500-deep proj chain (baseline RecursionError vs candidate iterative OK)
    p1500: list[dict[str, Any]] = [{"k": "const", "n": "x", "ls": []}]
    for i in range(1, 1500):
        p1500.append({"k": "proj", "i": 0, "e": i - 1})
    add("adv_deep_proj_1500", "adversarial_bounded", {"root": 1499, "nodes": p1500}, timing_trials=5, mem_trials=3, timeout_s=15.0)

    # 14. Huge nat literal (10**50000, cap 1000) — constructed in worker via special_builder
    add(
        "adv_huge_nat_50k_digits",
        "adversarial_bounded",
        None,
        kwargs={"max_emitted_bytes": 1000},
        timing_trials=5,
        mem_trials=3,
        timeout_s=15.0,
        special_builder="huge_nat_50k",
    )

    # 15. Huge str literal (500 KB, cap 1000)
    add(
        "adv_huge_str_500kb",
        "adversarial_bounded",
        None,
        kwargs={"max_emitted_bytes": 1000},
        timing_trials=5,
        mem_trials=3,
        timeout_s=15.0,
        special_builder="huge_str_500kb",
    )

    # 16. Aliased exponential universe level diamond (depth 20)
    add(
        "adv_alias_level_diamond_20",
        "adversarial_bounded",
        None,
        kwargs={},
        timing_trials=3,
        mem_trials=3,
        timeout_s=15.0,
        special_builder="alias_level_20",
    )

    return cases


RENDER_WORKER_CODE = r'''
import hashlib, json, resource, sys, time, tracemalloc
from pathlib import Path

payload = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
mode = sys.argv[2]  # "timing" or "memory"
warmups = int(sys.argv[3])

from src.morph.reverse import kernel_certificate as kc

special = payload.get("special_builder")
if special == "huge_nat_50k":
    dag = {"root": 0, "nodes": [{"k": "nat", "v": 10 ** 50000}]}
elif special == "huge_str_500kb":
    dag = {"root": 0, "nodes": [{"k": "str", "v": "a" * 500000}]}
elif special == "alias_level_20":
    lvl = {"k": "param", "n": "u"}
    for _ in range(20):
        lvl = {"k": "max", "a": lvl, "b": lvl}
    dag = {"root": 0, "nodes": [{"k": "const", "n": "Eq", "ls": [lvl]}]}
else:
    dag = payload["dag"]

ctx = payload["ctx"]
kwargs = payload["kwargs"]

def run_once():
    fresh = [0]
    out = kc._render_kernel_expr_dag(dag, ctx, fresh, **kwargs)
    return out, fresh[0]

if mode == "timing":
    for _ in range(warmups):
        try:
            run_once()
        except Exception:
            break
    t0 = time.perf_counter()
    status = "ok"
    err_type = None
    err_msg = None
    out_bytes = None
    out_sha = None
    fresh_end = None
    try:
        out, fresh_end = run_once()
        enc = out.encode("utf-8")
        out_bytes = len(enc)
        out_sha = hashlib.sha256(enc).hexdigest()
    except Exception as exc:
        status = "error"
        err_type = type(exc).__name__
        err_msg = str(exc)
    elapsed = time.perf_counter() - t0
    print(json.dumps({
        "status": status,
        "elapsed_s": elapsed,
        "error_type": err_type,
        "error_message": err_msg,
        "output_utf8_bytes": out_bytes,
        "output_sha256": out_sha,
        "fresh_end": fresh_end,
    }))
else:
    rss_before = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    tracemalloc.start()
    status = "ok"
    err_type = None
    err_msg = None
    out_bytes = None
    try:
        out, _ = run_once()
        out_bytes = len(out.encode("utf-8"))
    except Exception as exc:
        status = "error"
        err_type = type(exc).__name__
        err_msg = str(exc)
    _, peak_bytes = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    rss_after = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(json.dumps({
        "status": status,
        "error_type": err_type,
        "error_message": err_msg,
        "output_utf8_bytes": out_bytes,
        "tracemalloc_peak_bytes": peak_bytes,
        "ru_maxrss_before_bytes": rss_before,
        "ru_maxrss_after_bytes": rss_after,
        "ru_maxrss_delta_bytes": max(0, rss_after - rss_before),
    }))
'''


E2E_WORKER_CODE = r'''
import hashlib, json, resource, sys, time, tracemalloc
from pathlib import Path

workspace = Path(sys.argv[1])
source_file = Path(sys.argv[2])
decl_name = sys.argv[3]
mode = sys.argv[4]  # "timing" or "memory"

from src.morph.env_config import PROFILE_MATHLIB
from src.morph.reverse import kernel_certificate as kc
from src.morph.reverse.lean_environment import extract_declarations

source_text = source_file.read_text(encoding="utf-8")
extracted = extract_declarations(
    [decl_name],
    workspace,
    profile=PROFILE_MATHLIB,
    lean_source=source_text,
    source_file=str(source_file),
    value_depth=512,
    include_transitive_deps=True,
    proof_dag=True,
    timeout=180,
)[0]
if not extracted.ok:
    raise RuntimeError(f"pre-extraction failed: {extracted.error}")

kc._TRANSITIVE_DEPENDENCY_CACHE.clear()

if mode == "timing":
    t0 = time.perf_counter()
    res = kc.reconstruct_and_kernel_check(workspace, extracted, bundle=[extracted])
    elapsed = time.perf_counter() - t0
    gen_bytes = res.generated_lean.encode("utf-8")
    receipt_summary = None
    if res.receipts:
        r = res.receipts[0]
        receipt_summary = {
            "declaration": r.declaration,
            "axioms": list(r.axioms),
            "statement_definitional_equal": r.statement_definitional_equal,
            "source_emitted_statement_definitional_equal": r.source_emitted_statement_definitional_equal,
            "dependency_differences": list(r.dependency_differences),
            "lean_exit_code": r.lean_exit_code,
        }
    print(json.dumps({
        "status": "ok" if res.succeeded else "error",
        "succeeded": res.succeeded,
        "elapsed_s": elapsed,
        "errors": list(res.errors),
        "generated_utf8_bytes": len(gen_bytes),
        "generated_sha256": hashlib.sha256(gen_bytes).hexdigest(),
        "receipt": receipt_summary,
    }))
else:
    rss_before = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    tracemalloc.start()
    res = kc.reconstruct_and_kernel_check(workspace, extracted, bundle=[extracted])
    _, peak_bytes = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    rss_after = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(json.dumps({
        "status": "ok" if res.succeeded else "error",
        "succeeded": res.succeeded,
        "errors": list(res.errors),
        "tracemalloc_peak_bytes": peak_bytes,
        "ru_maxrss_before_bytes": rss_before,
        "ru_maxrss_after_bytes": rss_after,
        "ru_maxrss_delta_bytes": max(0, rss_after - rss_before),
    }))
'''


def run_worker(
    overlay: Path,
    worker_path: Path,
    args: list[str],
    timeout_s: float,
) -> dict[str, Any]:
    env = dict(os.environ)
    env["PYTHONPATH"] = str(overlay)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(
            [sys.executable, str(worker_path), *args],
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return {
            "status": "timeout",
            "elapsed_s": round(time.perf_counter() - t0, 6),
            "error_type": "TimeoutExpired",
            "error_message": f"exceeded {timeout_s}s trial timeout",
        }
    if proc.returncode != 0:
        return {
            "status": "error",
            "elapsed_s": round(time.perf_counter() - t0, 6),
            "error_type": f"SubprocessExit({proc.returncode})",
            "error_message": (proc.stderr or proc.stdout).strip()[-500:],
        }
    lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
    return json.loads(lines[-1])


def alternating_arms(n_pairs: int) -> list[str]:
    # A, B, B, A, A, B, ...
    seq: list[str] = []
    for i in range(n_pairs):
        if i % 2 == 0:
            seq.extend(["A", "B"])
        else:
            seq.extend(["B", "A"])
    return seq


def classify_pair(a_samples: list[dict[str, Any]], b_samples: list[dict[str, Any]]) -> dict[str, Any]:
    a0 = a_samples[0]
    b0 = b_samples[0]
    a_ok = a0.get("status") == "ok"
    b_ok = b0.get("status") == "ok"
    if a_ok and b_ok:
        same_bytes = a0.get("output_sha256") == b0.get("output_sha256") and a0.get("output_utf8_bytes") == b0.get("output_utf8_bytes")
        same_fresh = a0.get("fresh_end") == b0.get("fresh_end")
        outcome = "both_ok_byte_identical" if (same_bytes and same_fresh) else "both_ok_diff"
    elif a_ok and not b_ok:
        outcome = "old_only_accepted"
    elif (not a_ok) and b_ok:
        outcome = "new_only_accepted"
    else:
        outcome = "both_rejected_or_timeout"
    return {
        "classification": outcome,
        "baseline_status": a0.get("status"),
        "baseline_error_type": a0.get("error_type"),
        "baseline_error_message": a0.get("error_message"),
        "baseline_output_utf8_bytes": a0.get("output_utf8_bytes"),
        "baseline_output_sha256": a0.get("output_sha256"),
        "baseline_fresh_end": a0.get("fresh_end"),
        "candidate_status": b0.get("status"),
        "candidate_error_type": b0.get("error_type"),
        "candidate_error_message": b0.get("error_message"),
        "candidate_output_utf8_bytes": b0.get("output_utf8_bytes"),
        "candidate_output_sha256": b0.get("output_sha256"),
        "candidate_fresh_end": b0.get("fresh_end"),
    }


def main() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    baseline_bytes = subprocess.check_output(
        ["git", "show", f"{BASELINE_COMMIT}:src/morph/reverse/kernel_certificate.py"],
        cwd=REPO_ROOT,
    )
    candidate_bytes = (REPO_ROOT / "src" / "morph" / "reverse" / "kernel_certificate.py").read_bytes()

    ws_env = os.environ.get("MORPH_LEAN_WORKSPACE", "/private/tmp/morph-mathlib-isolated")
    workspace = Path(ws_env) if Path(ws_env).is_dir() else None
    env_info = collect_environment(baseline_bytes, candidate_bytes, workspace)

    real_source_file: Path | None = None
    real_cases: list[dict[str, Any]] = []
    if workspace is not None:
        print("[1/4] Extracting real Mathlib proof DAGs...", flush=True)
        real_source_file, real_cases = extract_real_mathlib_fixtures(workspace)
        for c in real_cases:
            c["timing_trials"] = 7
            c["mem_trials"] = 3
            c["timeout_s"] = 35.0
            c["special_builder"] = None
            print(f"  extracted {c['case_id']}: {c['node_count']} nodes, sha256={c['dag_sha256'][:12]}", flush=True)

    all_render_cases = real_cases + build_synthetic_and_adversarial_cases()

    with tempfile.TemporaryDirectory(prefix="morph_ab_") as tmp_str:
        tmp_root = Path(tmp_str)
        overlay_a, overlay_b = build_overlays(tmp_root, baseline_bytes, candidate_bytes)
        overlays = {"A": overlay_a, "B": overlay_b}
        render_worker = tmp_root / "render_worker.py"
        render_worker.write_text(RENDER_WORKER_CODE, encoding="utf-8")
        e2e_worker = tmp_root / "e2e_worker.py"
        e2e_worker.write_text(E2E_WORKER_CODE, encoding="utf-8")

        print(f"[2/4] Running renderer-only A/B timing & memory trials ({len(all_render_cases)} cases)...", flush=True)
        render_results: list[dict[str, Any]] = []
        for idx, case in enumerate(all_render_cases, 1):
            cid = case["case_id"]
            payload_path = tmp_root / f"case_{idx}.json"
            payload_path.write_text(
                json.dumps({
                    "dag": case["dag"],
                    "ctx": case["ctx"],
                    "kwargs": case["kwargs"],
                    "special_builder": case["special_builder"],
                }),
                encoding="utf-8",
            )
            warmups = 0 if case["stratum"] == "adversarial_bounded" else 2
            timing_raw: dict[str, list[dict[str, Any]]] = {"A": [], "B": []}
            timing_order = alternating_arms(case["timing_trials"])
            for arm in timing_order:
                sample = run_worker(
                    overlays[arm],
                    render_worker,
                    [str(payload_path), "timing", str(warmups)],
                    case["timeout_s"],
                )
                timing_raw[arm].append(sample)

            mem_raw: dict[str, list[dict[str, Any]]] = {"A": [], "B": []}
            mem_order = alternating_arms(case["mem_trials"])
            for arm in mem_order:
                sample = run_worker(
                    overlays[arm],
                    render_worker,
                    [str(payload_path), "memory", "0"],
                    case["timeout_s"],
                )
                mem_raw[arm].append(sample)

            a_times = [s["elapsed_s"] for s in timing_raw["A"] if s.get("status") != "timeout" and "elapsed_s" in s]
            b_times = [s["elapsed_s"] for s in timing_raw["B"] if s.get("status") != "timeout" and "elapsed_s" in s]
            a_tm = [float(s["tracemalloc_peak_bytes"]) for s in mem_raw["A"] if "tracemalloc_peak_bytes" in s]
            b_tm = [float(s["tracemalloc_peak_bytes"]) for s in mem_raw["B"] if "tracemalloc_peak_bytes" in s]
            a_rss = [float(s["ru_maxrss_delta_bytes"]) for s in mem_raw["A"] if "ru_maxrss_delta_bytes" in s]
            b_rss = [float(s["ru_maxrss_delta_bytes"]) for s in mem_raw["B"] if "ru_maxrss_delta_bytes" in s]

            a_med = summarize_numeric(a_times)["median"]
            b_med = summarize_numeric(b_times)["median"]
            speedup = round(a_med / b_med, 4) if (a_med and b_med and b_med > 0) else None
            parity = classify_pair(timing_raw["A"], timing_raw["B"])

            entry = {
                "case_id": cid,
                "stratum": case["stratum"],
                "node_count": case["node_count"],
                "dag_sha256": case["dag_sha256"],
                "kwargs": case["kwargs"],
                "timeout_s": case["timeout_s"],
                "warmups": warmups,
                "timing_order": timing_order,
                "mem_order": mem_order,
                "parity": parity,
                "timing_summary_s": {
                    "baseline_A": summarize_numeric(a_times),
                    "candidate_B": summarize_numeric(b_times),
                    "ratio_A_over_B": speedup,
                    "baseline_timeouts": sum(1 for s in timing_raw["A"] if s.get("status") == "timeout"),
                    "candidate_timeouts": sum(1 for s in timing_raw["B"] if s.get("status") == "timeout"),
                },
                "memory_summary_bytes": {
                    "baseline_A_tracemalloc_peak": summarize_numeric(a_tm),
                    "candidate_B_tracemalloc_peak": summarize_numeric(b_tm),
                    "baseline_A_rss_delta": summarize_numeric(a_rss),
                    "candidate_B_rss_delta": summarize_numeric(b_rss),
                    "baseline_timeouts": sum(1 for s in mem_raw["A"] if s.get("status") == "timeout"),
                    "candidate_timeouts": sum(1 for s in mem_raw["B"] if s.get("status") == "timeout"),
                },
                "raw_timing_samples": timing_raw,
                "raw_memory_samples": mem_raw,
            }
            render_results.append(entry)
            print(
                f"  [{idx}/{len(all_render_cases)}] {cid}: {parity['classification']} | "
                f"A_med={a_med}s B_med={b_med}s ratio={speedup}",
                flush=True,
            )

        e2e_results: list[dict[str, Any]] = []
        if workspace is not None and real_source_file is not None:
            e2e_targets = [
                ("e2e_generic_rfl", "MorphDagBenchFixture20261219.generic_replay"),
                ("e2e_tensor_add", "MorphDagBenchFixture20261219.tensor_add_replay"),
                ("e2e_ring_poly", "MorphDagBenchFixture20261219.ring_poly"),
            ]
            print(f"[3/4] Running end-to-end kernel certification A/B trials ({len(e2e_targets)} theorems)...", flush=True)
            for label, decl_name in e2e_targets:
                # 1 warmup pair discarded
                for arm in ("A", "B"):
                    run_worker(overlays[arm], e2e_worker, [str(workspace), str(real_source_file), decl_name, "timing"], 240.0)
                t_raw: dict[str, list[dict[str, Any]]] = {"A": [], "B": []}
                t_order = alternating_arms(3)
                for arm in t_order:
                    t_raw[arm].append(
                        run_worker(overlays[arm], e2e_worker, [str(workspace), str(real_source_file), decl_name, "timing"], 240.0)
                    )
                m_raw: dict[str, list[dict[str, Any]]] = {"A": [], "B": []}
                m_order = alternating_arms(2)
                for arm in m_order:
                    m_raw[arm].append(
                        run_worker(overlays[arm], e2e_worker, [str(workspace), str(real_source_file), decl_name, "memory"], 240.0)
                    )
                a_t = [s["elapsed_s"] for s in t_raw["A"] if s.get("status") != "timeout" and "elapsed_s" in s]
                b_t = [s["elapsed_s"] for s in t_raw["B"] if s.get("status") != "timeout" and "elapsed_s" in s]
                a_tm = [float(s["tracemalloc_peak_bytes"]) for s in m_raw["A"] if "tracemalloc_peak_bytes" in s]
                b_tm = [float(s["tracemalloc_peak_bytes"]) for s in m_raw["B"] if "tracemalloc_peak_bytes" in s]
                a0, b0 = t_raw["A"][0], t_raw["B"][0]
                e2e_entry = {
                    "case_id": label,
                    "declaration": decl_name,
                    "timing_order": t_order,
                    "mem_order": m_order,
                    "baseline_succeeded": a0.get("succeeded"),
                    "candidate_succeeded": b0.get("succeeded"),
                    "generated_lean_identical": (
                        a0.get("generated_sha256") == b0.get("generated_sha256")
                        and a0.get("generated_utf8_bytes") == b0.get("generated_utf8_bytes")
                    ),
                    "generated_utf8_bytes_A": a0.get("generated_utf8_bytes"),
                    "generated_utf8_bytes_B": b0.get("generated_utf8_bytes"),
                    "generated_sha256_A": a0.get("generated_sha256"),
                    "generated_sha256_B": b0.get("generated_sha256"),
                    "receipt_parity": a0.get("receipt") == b0.get("receipt"),
                    "timing_summary_s": {
                        "baseline_A": summarize_numeric(a_t),
                        "candidate_B": summarize_numeric(b_t),
                    },
                    "memory_summary_bytes": {
                        "baseline_A_tracemalloc_peak": summarize_numeric(a_tm),
                        "candidate_B_tracemalloc_peak": summarize_numeric(b_tm),
                    },
                    "raw_timing_samples": t_raw,
                    "raw_memory_samples": m_raw,
                }
                e2e_results.append(e2e_entry)
                print(
                    f"  {label}: A_ok={e2e_entry['baseline_succeeded']} B_ok={e2e_entry['candidate_succeeded']} "
                    f"lean_eq={e2e_entry['generated_lean_identical']} "
                    f"A_med={e2e_entry['timing_summary_s']['baseline_A']['median']}s "
                    f"B_med={e2e_entry['timing_summary_s']['candidate_B']['median']}s",
                    flush=True,
                )

    report = {
        "environment": env_info,
        "renderer_only": render_results,
        "end_to_end_certification": e2e_results,
    }
    RESULTS_PATH.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"[4/4] Saved raw results to {RESULTS_PATH}", flush=True)


if __name__ == "__main__":
    main()
