#!/usr/bin/env python3
"""MORPH Round 8 M4: persistent Mathlib theorem-index cost measurement.

Measures build (cold only under --rebuild), load, exact-name lookup,
token search, environment verification (cold elaboration vs cached), and
reverse-description costs of the environment-backed linker, then writes a
machine-readable report to benchmarks/results/round08/env_index_report.json.

Cold verification measurements use a throwaway linker cache so they never
disturb the shared on-disk linker cache.

Usage:
  python3 benchmarks/scripts/index_env_report.py            # warm-load measurement
  python3 benchmarks/scripts/index_env_report.py --rebuild  # cold-build + measurement
"""

from __future__ import annotations

import argparse
import json
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO))

from src.morph.env_config import PROFILE_MATHLIB, resolve_environment  # noqa: E402
from src.morph.passes.env_index import TheoremIndex  # noqa: E402
from src.morph.passes.linker import EnvironmentLinker, LinkerQuery  # noqa: E402
from src.morph.passes.theorem_registry import TheoremRegistry  # noqa: E402

RESULTS = REPO / "benchmarks" / "results" / "round08"


def _git_commit() -> str:
    try:
        return subprocess.run(
            ["git", "rev-parse", "HEAD"],
            cwd=REPO, capture_output=True, text=True, timeout=10,
        ).stdout.strip()
    except Exception:
        return "unknown"


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--rebuild", action="store_true",
                    help="force a cold rebuild of the persistent index before measuring")
    args = ap.parse_args()

    env_info = resolve_environment(REPO, profile=PROFILE_MATHLIB)
    if not env_info.mathlib_available:
        print("mathlib workspace unavailable; cannot measure the environment index")
        return 2

    cache_dir = REPO / ".morph_cache"
    rebuilt_this_run = False
    if args.rebuild:
        d = TheoremIndex.dir_for(env_info, cache_dir)
        if d.exists():
            shutil.rmtree(d)
            rebuilt_this_run = True

    # ---- load measurements (fresh loads, bypassing the process-wide cache)
    load_times_ms: list[float] = []
    idx = None
    for _ in range(3):
        t0 = time.perf_counter()
        loaded = TheoremIndex.load(env_info, cache_dir)
        load_times_ms.append(round((time.perf_counter() - t0) * 1000.0, 1))
        if loaded is not None and idx is None:
            idx = loaded
    if idx is None:
        print("index load failed; run with --rebuild to force a cold build")
        return 3

    # ---- exact-name lookup measurements
    lookup_names = [
        "Matrix.det_mul",
        "abs_real_inner_le_norm",
        "Nat.add_comm",
        "Matrix.definitely_not_a_real_theorem",
    ]
    lookup_samples_ms: list[float] = []
    lookup_outcomes: dict[str, str] = {}
    for name in lookup_names:
        for _ in range(5):
            t0 = time.perf_counter()
            row = idx.lookup(name)
            lookup_samples_ms.append(round((time.perf_counter() - t0) * 1000.0, 4))
        lookup_outcomes[name] = "found" if row is not None else "absent"

    # ---- search measurements (representative queries)
    search_queries = [
        (("det_mul",), "=", ("Matrix",)),
        (("abs_real_inner_le_norm",), "", ()),
        (("add_comm",), "=", ()),
        (("continuous", "comp"), "", ()),
    ]
    search_samples: list[dict] = []
    for tokens, relation, namespaces in search_queries:
        t0 = time.perf_counter()
        hits = idx.search(tokens, relation=relation, namespaces=namespaces, limit=10)
        ms = round((time.perf_counter() - t0) * 1000.0, 2)
        search_samples.append({
            "tokens": list(tokens),
            "relation": relation,
            "namespaces": list(namespaces),
            "hits": len(hits),
            "top": hits[0].row.name if hits else None,
            "ms": ms,
        })

    # ---- verification measurements: cold elaboration uses a throwaway cache
    with tempfile.TemporaryDirectory(prefix="morph_r8_verify_") as tmp:
        probe = EnvironmentLinker(env_info, cache_dir=Path(tmp))
        t0 = time.perf_counter()
        cold1 = probe.verify_declaration_exists(
            "Matrix.det_mul", ("Mathlib.LinearAlgebra.Matrix.Determinant.Basic",))
        cold1_ms = round((time.perf_counter() - t0) * 1000.0, 1)
        t0 = time.perf_counter()
        warm1 = probe.verify_declaration_exists(
            "Matrix.det_mul", ("Mathlib.LinearAlgebra.Matrix.Determinant.Basic",))
        warm1_ms = round((time.perf_counter() - t0) * 1000.0, 1)
        t0 = time.perf_counter()
        cold2 = probe.verify_declaration_exists(
            "abs_real_inner_le_norm", ("Mathlib.Data.Real.Basic",))
        cold2_ms = round((time.perf_counter() - t0) * 1000.0, 1)
    verify_outcomes = {
        "cold_matrix_det_mul": cold1 is not None,
        "cold_import_module_matrix_det_mul": getattr(cold1, "import_module", None),
        "warm_matrix_det_mul": warm1 is not None,
        "cold_legacy_import_rescue": cold2 is not None,
        "cold_import_module_rescue": getattr(cold2, "import_module", None),
    }

    # ---- reverse-description measurement
    registry = TheoremRegistry(REPO, profile=PROFILE_MATHLIB)
    t0 = time.perf_counter()
    desc = registry.describe_theorem("abs_real_inner_le_norm")
    describe_ms = round((time.perf_counter() - t0) * 1000.0, 1)

    report = {
        "generated_at_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "compiler_commit": _git_commit(),
        "rebuilt_this_run": rebuilt_this_run,
        "index": idx.meta.to_dict(),
        "measurements": {
            "load_ms": {
                "samples": load_times_ms,
                "median": round(statistics.median(load_times_ms), 1),
                "note": "fresh TheoremIndex.load() calls from the disk cache; "
                        "the process-wide cache serves repeat loads without re-parsing",
            },
            "lookup_ms": {
                "samples": lookup_samples_ms,
                "median": round(statistics.median(lookup_samples_ms), 4),
                "mean": round(statistics.fmean(lookup_samples_ms), 4),
                "outcomes": lookup_outcomes,
            },
            "search_ms": search_samples,
            "verify_ms": {
                "cold_matrix_det_mul": cold1_ms,
                "warm_matrix_det_mul": warm1_ms,
                "cold_legacy_import_rescue": cold2_ms,
                "outcomes": verify_outcomes,
                "note": "cold measurements use a throwaway linker cache; the "
                        "rescue case elaborates under the indexed declaring module",
            },
            "describe_ms": {
                "abs_real_inner_le_norm": describe_ms,
                "description_chars": len(desc),
                "note": "includes on-demand Lean extraction and IR decoding",
            },
        },
    }

    RESULTS.mkdir(parents=True, exist_ok=True)
    out = RESULTS / "env_index_report.json"
    out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"wrote {out}")
    print(json.dumps(report["measurements"], indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
