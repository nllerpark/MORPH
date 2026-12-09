#!/usr/bin/env python3
"""MORPH post-milestone longitudinal rerun of the frozen small-model benchmark.

Re-executes the frozen reference suite v1 (benchmarks/frozen/reference_suite_v1.json)
against the installed reference models and arms A/B/C/E at the CURRENT compiler
HEAD. The frozen Round 7 baseline (benchmarks/results/round07/) is never read
for writing, renamed, or modified; all records go to
benchmarks/results/round08/post_compiler/.

Protocol identity is enforced, not assumed:
  - the frozen suite and statement digests must match those recorded in the
    round07 manifest's completed full baseline run, otherwise the runner aborts;
  - prompts, controls, repair budgets, kernel verification, independent axiom
    audits, and the independent statement-equivalence checker are reused
    verbatim from benchmarks/scripts/run_frozen_baseline.py (imported, not
    copied);
  - the runner never modifies compiler behavior; it records the actual
    compiler HEAD and aborts if the working tree is dirty under
    src/, src/lean/, or tests/.

Arms D/F remain pending: the frozen suite defines no prompt template for D and
no definition for F. Enabling them requires an explicit protocol amendment
(author decision), not a silent harness change. No placeholder numbers.

Usage:
  python3 benchmarks/scripts/run_post_milestone_baseline.py            # full
  python3 benchmarks/scripts/run_post_milestone_baseline.py --dry-run  # plan only
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import platform
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO))
sys.path.insert(0, str(REPO / "benchmarks"))

# Import the frozen runner module verbatim; reuse its cell machinery.
_spec = importlib.util.spec_from_file_location(
    "run_frozen_baseline", REPO / "benchmarks" / "scripts" / "run_frozen_baseline.py"
)
assert _spec and _spec.loader
fr = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(fr)

from src.morph.pipeline import MorphCompiler  # noqa: E402

OUT_ROOT = REPO / "benchmarks" / "results" / "round08" / "post_compiler"
RUNS_ROOT = OUT_ROOT / "runs"
MANIFEST_PATH = OUT_ROOT / "manifest.json"
FROZEN_MANIFEST = REPO / "benchmarks" / "results" / "round07" / "manifest.json"
FROZEN_FULL_RUN = REPO / "benchmarks" / "results" / "round07" / "baseline" / "runs" / "baseline_full"
RUN_ID = "post_milestone_full"


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--dry-run", action="store_true", help="plan only; no inference")
    ap.add_argument("--models", nargs="*", default=fr.MODEL_ORDER)
    args = ap.parse_args()

    # --- protocol identity enforcement -------------------------------------
    suite = json.loads(fr.SUITE_PATH.read_text(encoding="utf-8"))
    statements_doc = json.loads(fr.STATEMENTS_PATH.read_text(encoding="utf-8"))
    statements = statements_doc["statements"]
    models_json = json.loads(fr.MODELS_PATH.read_text(encoding="utf-8"))
    by_tag = {m["tag"]: m for m in models_json["models"]}
    suite_digest = fr.shasum256(fr.SUITE_PATH)
    statements_digest = fr.shasum256(fr.STATEMENTS_PATH)

    frozen_manifest = json.loads(FROZEN_MANIFEST.read_text(encoding="utf-8"))
    frozen_entry = next(
        (r for r in frozen_manifest.get("suite_v1_runs", [])
         if r.get("run_id") == "baseline_full" and r.get("stage") == "full"),
        None,
    )
    if frozen_entry is None:
        print("ABORT: frozen round07 full baseline entry not found in manifest", flush=True)
        return 1
    if frozen_entry.get("suite_digest") != suite_digest:
        print("ABORT: frozen suite digest mismatch — protocol changed since freeze", flush=True)
        return 1
    if frozen_entry.get("statements_digest") != statements_digest:
        print("ABORT: frozen statement digest mismatch — protocol changed since freeze", flush=True)
        return 1
    if not FROZEN_FULL_RUN.exists():
        print("ABORT: frozen baseline run directory missing", flush=True)
        return 1

    # --- compiler tree assertion (post-milestone variant) -------------------
    head = fr.git("rev-parse", "HEAD").strip()
    dirty = fr.git("status", "--porcelain", "--", "src", "src/lean", "tests").strip()
    if dirty:
        print("ABORT: working tree dirty under src/, src/lean/, tests/:\n" + dirty, flush=True)
        return 1

    problems = suite["problems"]  # all 40 frozen problems
    controls = suite["controls"]
    forbidden = tuple(controls["leak_guard"]["forbidden_tokens"])
    arms_spec = suite["arms"]
    for arm in fr.RUNNABLE_ARMS:
        assert arms_spec[arm]["status"] == "runnable", f"arm {arm} not runnable"
    pending = {a: s.get("blocker") for a, s in arms_spec.items() if s.get("status") != "runnable"}

    run_dir = RUNS_ROOT / RUN_ID
    if run_dir.exists() and not args.dry_run:
        stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
        kind = "completed" if (run_dir / "COMPLETED").exists() else "incomplete"
        prev_id = f"{RUN_ID}_{kind}_{stamp}"
        run_dir.rename(RUNS_ROOT / prev_id)
        print(f"[{RUN_ID}] prior {kind} run preserved at {prev_id}", flush=True)
    art_dir = run_dir / "artifacts"
    if not args.dry_run:
        art_dir.mkdir(parents=True, exist_ok=True)

    compiler = MorphCompiler(REPO, profile="lean-mathlib")
    workspace = compiler.env_info.workspace_dir

    provenance: dict[str, Any] = {
        "run_id": RUN_ID,
        "run_kind": "post_milestone_longitudinal_rerun",
        "stage": "full",
        "started_utc": utc_now(),
        "suite": {
            "path": str(fr.SUITE_PATH.relative_to(REPO)),
            "digest": suite_digest,
            "suite_id": suite["suite_id"],
        },
        "statements": {
            "path": str(fr.STATEMENTS_PATH.relative_to(REPO)),
            "digest": statements_digest,
        },
        "protocol_identity": {
            "verified_against": "benchmarks/results/round07/manifest.json (baseline_full, stage=full)",
            "suite_digest_match": True,
            "statements_digest_match": True,
            "frozen_compiler_commit": frozen_entry.get("compiler_commit"),
        },
        "compiler_commit": head,
        "harness_commit": head,
        "compiler_tree_assertion": (
            "working tree clean under src/, src/lean/, tests/ at startup; "
            "compiler_commit is the actual HEAD (post-milestone rerun, not the frozen commit)"
        ),
        "frozen_baseline_preserved": {
            "path": str(FROZEN_FULL_RUN.relative_to(REPO)),
            "modified": False,
        },
        "host": {
            "platform": platform.platform(),
            "python": sys.version.split()[0],
            "memory_at_start": fr.memory_snapshot(),
            "ollama_ps_at_start": fr.ollama_ps(),
        },
        "models": [],
        "controls": controls,
        "arms": fr.RUNNABLE_ARMS,
        "pending_arms": pending,
        "resource_policy": (
            "Models run sequentially; the resident 35B development model is never "
            "unloaded or interrupted; memory and ollama ps snapshots recorded per attempt."
        ),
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

    print(f"[{RUN_ID}] compiler={head[:7]} workspace={workspace}", flush=True)
    print(f"[{RUN_ID}] suite={suite_digest[:20]} statements={statements_digest[:20]}", flush=True)

    if args.dry_run:
        n = len(problems) * len(args.models) * len(fr.RUNNABLE_ARMS)
        print(f"[{RUN_ID}] DRY RUN: {len(problems)} problems x {len(args.models)} models "
              f"x {len(fr.RUNNABLE_ARMS)} arms = {n} cells", flush=True)
        return 0

    if not (run_dir / "provenance.json").exists():
        (run_dir / "provenance.json").write_text(json.dumps(provenance, indent=2), encoding="utf-8")

    all_rows: list[dict[str, Any]] = []
    t_start = time.perf_counter()
    for model in args.models:
        model_dir = art_dir / model.replace(":", "_")
        model_dir.mkdir(parents=True, exist_ok=True)
        astart = fr.astop_summary()
        print(f"[{RUN_ID}] === model {model} (astop: {astart[:120]})", flush=True)
        probe_err = fr.probe_model(model, controls)
        if probe_err is not None:
            (run_dir / "PROBE_FAILED.json").write_text(
                json.dumps({"model": model, "error": probe_err, "utc": utc_now()}, indent=2),
                encoding="utf-8")
            print(f"[{RUN_ID}] PROBE FAILED for {model}: {probe_err} — aborting", flush=True)
            return 2
        first_of_model = True
        for problem in problems:
            tid = problem["id"]
            for arm in fr.RUNNABLE_ARMS:
                spec = arms_spec[arm]
                messages = fr.build_messages(arm, spec, problem)
                guard = fr.leak_guard_check(arm, messages, forbidden)
                try:
                    if arm in fr.DIRECT_ARMS:
                        rows = fr.run_direct_arm(model, arm, spec, problem, messages,
                                                 controls, statements, workspace, model_dir)
                    else:
                        rows = fr.run_morph_arm(model, arm, spec, problem, messages,
                                                controls, statements, workspace, model_dir,
                                                compiler)
                except Exception as exc:  # noqa: BLE001
                    rows = [{
                        "model": model, "arm": arm, "id": tid, "family": problem["family"],
                        "held_out": problem["held_out"], "turn": 0,
                        "request": {"messages": json.loads(json.dumps(messages)), "options": controls},
                        "response": {"prompt_eval_count": 0, "eval_count": 0, "wall_s": 0.0,
                                     "think_fallback_used": False, "api_retry_used": False,
                                     "error": f"INFRA_ERROR {type(exc).__name__}: {exc}"},
                        "response_content_len": 0,
                        "extraction": {"mode": "infra_error", "lang": fr.ARM_BLOCK_LANG[arm],
                                       "source_len": 0},
                        "artifacts": {}, "kernel": None, "statement_check": {"checked": False},
                        "morph": None,
                        "outcome": {"verified": False, "first_pass": False,
                                    "certified_statement": False, "comparable_certified": False,
                                    "stmt_preserved_external": None,
                                    "failure_category": "infra_error"},
                        "host": {"memory": fr.memory_snapshot(), "ollama_ps": fr.ollama_ps()},
                    }]
                    (model_dir / f"{tid}_{arm}_INFRA_ERROR.txt").write_text(repr(exc), encoding="utf-8")
                for r in rows:
                    r["run_id"] = RUN_ID
                    r["leak_guard"] = guard
                all_rows.extend(rows)
                with (run_dir / "rows.jsonl").open("a", encoding="utf-8") as fh:
                    for r in rows:
                        fh.write(json.dumps(r, ensure_ascii=False) + "\n")
                last = rows[-1]["outcome"] if rows else {}
                print(
                    f"[{RUN_ID}] {model} {arm} {tid}: verified={last.get('verified')} "
                    f"cert={last.get('certified_statement')} ext_stmt={last.get('stmt_preserved_external')} "
                    f"cat={last.get('failure_category')}",
                    flush=True,
                )
            if first_of_model:
                ps = [m for m in fr.ollama_ps() if m.get("name") == model]
                if ps:
                    for entry in provenance["models"]:
                        if entry["tag"] == model:
                            entry["effective_context_length"] = ps[0].get("context_length")
                first_of_model = False
        aend = fr.astop_summary()
        print(f"[{RUN_ID}] === model {model} done (astop: {aend[:120]})", flush=True)

    provenance["finished_utc"] = utc_now()
    provenance["wall_total_s"] = round(time.perf_counter() - t_start, 1)
    (run_dir / "provenance.json").write_text(json.dumps(provenance, indent=2), encoding="utf-8")

    with (run_dir / "rows.jsonl").open("w", encoding="utf-8") as fh:
        for r in all_rows:
            fh.write(json.dumps(r, ensure_ascii=False) + "\n")
    cells = fr.aggregate_cells(all_rows)
    with (run_dir / "cells.jsonl").open("w", encoding="utf-8") as fh:
        for c in cells:
            fh.write(json.dumps(c, ensure_ascii=False) + "\n")

    summary = fr.summarize(RUN_ID, "full", cells, None)
    (run_dir / "summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    (run_dir / "COMPLETED").write_text(utc_now() + "\n", encoding="utf-8")

    manifest = {
        "manifest_kind": "post_milestone_longitudinal_rerun",
        "suite_id": suite["suite_id"],
        "suite_digest": suite_digest,
        "statements_digest": statements_digest,
        "protocol_identity": provenance["protocol_identity"],
        "compiler_commit": head,
        "harness_commit": head,
        "models": args.models,
        "problems_n": len(problems),
        "problem_ids": [p["id"] for p in problems],
        "arms": fr.RUNNABLE_ARMS,
        "pending_arms": pending,
        "frozen_baseline_preserved": provenance["frozen_baseline_preserved"],
        "runs": [{
            "run_id": RUN_ID,
            "stage": "full",
            "suite_id": suite["suite_id"],
            "suite_digest": suite_digest,
            "statements_digest": statements_digest,
            "compiler_commit": head,
            "harness_commit": head,
            "models": args.models,
            "problems_n": len(problems),
            "problem_ids": [p["id"] for p in problems],
            "arms": fr.RUNNABLE_ARMS,
            "pending_arms": sorted(pending),
            "utc": provenance["started_utc"],
            "wall_total_s": provenance["wall_total_s"],
            "records": str((run_dir / "rows.jsonl").relative_to(REPO)),
            "cells": str((run_dir / "cells.jsonl").relative_to(REPO)),
            "summary": str((run_dir / "summary.json").relative_to(REPO)),
            "provenance": str((run_dir / "provenance.json").relative_to(REPO)),
            "gate": None,
            "gate_passed": None,
        }],
    }
    MANIFEST_PATH.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(f"[{RUN_ID}] DONE rows={len(all_rows)} cells={len(cells)} wall={provenance['wall_total_s']}s",
          flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
