"""MORPH benchmark reporting engine (policy section 8).

Single source of headline benchmark numbers. Reads ONLY machine-readable
records (benchmarks/models.json, benchmarks/frozen/, benchmarks/results/,
raw result JSONs), validates schemas, recomputes aggregates from raw rows,
detects drift between historical documents and raw records, and regenerates:

  - docs/SMALL_MODEL_RESULTS.md          (full generated results document)
  - benchmarks/plots/*.svg               (grouped bar charts, one per round)
  - the README section between the AUTO-GENERATED markers

Usage:
  python3 benchmarks/scripts/report_benchmarks.py            # regenerate
  python3 benchmarks/scripts/report_benchmarks.py --check    # validate only, exit 1 on drift

Headline numbers are never maintained by hand.
"""

from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path
from typing import Any, Callable

REPO = Path(__file__).resolve().parents[2]
B = REPO / "benchmarks"
DOCS = REPO / "docs"
PLOTS = B / "plots"
README = REPO / "README.md"

BEGIN_MARKER = "<!-- BEGIN AUTO-GENERATED: SMALL MODEL BENCHMARKS (scripts/report_benchmarks.py) -->"
END_MARKER = "<!-- END AUTO-GENERATED: SMALL MODEL BENCHMARKS -->"

POST_MILESTONE_KEY = "round08_post_compiler"
POST_MILESTONE_MANIFEST = B / "results" / "round08" / "post_compiler" / "manifest.json"

MODEL_COLORS = {
    "llama3.1:8b": "#4C78A8",
    "qwen3.5:9b": "#F58518",
    "qwen3.5:4b": "#54A24B",
    "qwen4:35b-a3b-nvfp4": "#B279A2",
    "qwen4:35b-a3b-mlx-bf16": "#B279A2",
    "gemma4:26b": "#E45756",
    "frozen (Round 7)": "#6B9AC4",
    "rerun (Round 8)": "#E45756",
}
DEFAULT_COLOR = "#9D9D9D"

FAILURES: list[str] = []


def fail(msg: str) -> None:
    FAILURES.append(msg)
    print(f"[FAIL] {msg}")


def ok(msg: str) -> None:
    print(f"[ok]   {msg}")


# ---------------------------------------------------------------- loading

def load_json(path: Path) -> Any:
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except Exception as exc:
        fail(f"cannot load {path}: {exc}")
        raise


def load_records() -> dict[str, Any]:
    models = load_json(B / "models.json")
    suite = load_json(B / "frozen" / "reference_suite_v1.json")
    manifests = {}
    for p in sorted((B / "results").glob("round*/manifest.json")):
        manifests[p.parent.name] = load_json(p)
    validate_models(models)
    validate_suite(suite)
    for name, m in manifests.items():
        validate_manifest(name, m)
    if POST_MILESTONE_MANIFEST.exists():
        pm = load_json(POST_MILESTONE_MANIFEST)
        validate_post_milestone_manifest(POST_MILESTONE_KEY, pm, suite)
        manifests[POST_MILESTONE_KEY] = pm
    return {"models": models, "suite": suite, "manifests": manifests}


def validate_models(models: dict) -> None:
    assert models.get("schema_version") == 1, "models.json schema_version"
    required = {"tag", "role", "installed", "architecture", "quantization", "used_in_rounds"}
    for m in models.get("models", []):
        missing = required - set(m)
        if missing:
            fail(f"models.json entry {m.get('tag', '?')}: missing {sorted(missing)}")
    for m in models.get("missing_reference_models", []):
        if "status" not in m:
            fail("models.json missing_reference_models entry lacks status")
        if m.get("status") == "not_installed" and "restoration_requirement" not in m:
            fail("models.json not_installed entry lacks restoration_requirement")
    ok("models.json schema valid")


def validate_suite(suite: dict) -> None:
    assert suite.get("schema_version") == 1, "suite schema_version"
    assert suite.get("suite_id") == "morph-reference-v1", "suite_id"
    problems = suite.get("problems", [])
    if len(problems) != 40:
        fail(f"frozen suite: expected 40 problems, found {len(problems)}")
    arms = suite.get("arms", {})
    for arm in ("A_direct_lean", "B_assisted_lean", "C_morph_python", "D_morph_tex", "E_morph_discourse", "F_combined_frontends"):
        if arm not in arms:
            fail(f"frozen suite missing arm {arm}")
    for arm, spec in arms.items():
        if spec.get("status") == "runnable" and not spec.get("system_prompt"):
            fail(f"frozen suite arm {arm} runnable but no system_prompt")
    ok(f"frozen suite valid ({len(problems)} problems, {len(arms)} arms)")


def validate_manifest(name: str, m: dict) -> None:
    if m.get("schema_version") != 1:
        fail(f"{name}: schema_version != 1")
    if not m.get("models"):
        fail(f"{name}: no models recorded")
    for rel in m.get("raw_artifacts", []):
        if not (REPO / rel).exists():
            fail(f"{name}: raw artifact missing on disk: {rel}")
    if m.get("status") == "completed_historical" and not m.get("historical_document_claims"):
        fail(f"{name}: completed round without historical_document_claims")
    ok(f"{name}: manifest valid")


def validate_post_milestone_manifest(name: str, m: dict, suite: dict) -> None:
    """Validator for the Round 8 post-milestone longitudinal rerun manifest.

    This manifest family (manifest_kind == post_milestone_longitudinal_rerun)
    deliberately lives outside results/round*/manifest.json and carries no
    schema_version field of its own. Instead it enforces full protocol
    identity with the frozen Round 7 suite: identical suite and statements
    digests, identical 40 problem IDs, the same four runnable arms, explicitly
    recorded pending arms, and on-disk raw artifacts for every run.
    """
    if m.get("manifest_kind") != "post_milestone_longitudinal_rerun":
        fail(f"{name}: manifest_kind != post_milestone_longitudinal_rerun")
    if m.get("schema_version", 1) != 1:
        fail(f"{name}: unexpected schema_version {m.get('schema_version')!r}")
    if m.get("suite_id") != suite.get("suite_id"):
        fail(f"{name}: suite_id {m.get('suite_id')!r} != frozen {suite.get('suite_id')!r}")
    cur_suite = shasum256(B / "frozen" / "reference_suite_v1.json")
    cur_stmts = shasum256(B / "frozen" / "reference_statements_v1.json")
    if m.get("suite_digest") != cur_suite:
        fail(
            f"{name}: protocol identity broken: recorded suite_digest "
            f"{m.get('suite_digest')} != current frozen {cur_suite}"
        )
    if m.get("statements_digest") != cur_stmts:
        fail(
            f"{name}: protocol identity broken: recorded statements_digest "
            f"{m.get('statements_digest')} != current frozen {cur_stmts}"
        )
    if not m.get("models"):
        fail(f"{name}: no models recorded")
    if m.get("problems_n") != len(suite.get("problems", [])):
        fail(f"{name}: problems_n != frozen suite size")
    if m.get("problem_ids") != [p["id"] for p in suite.get("problems", [])]:
        fail(f"{name}: problem_ids differ from the frozen suite")
    expected_arms = ["A_direct_lean", "B_assisted_lean", "C_morph_python", "E_morph_discourse"]
    if m.get("arms") != expected_arms:
        fail(f"{name}: arms {m.get('arms')} != runnable arms {expected_arms}")
    pending = m.get("pending_arms") or []
    if not pending:
        fail(f"{name}: pending_arms empty; arms D/F must remain explicitly pending until a protocol amendment")
    fb = m.get("frozen_baseline_preserved")
    if isinstance(fb, dict):
        if fb.get("modified") is not False:
            fail(f"{name}: frozen_baseline_preserved.modified is not false")
        rel = fb.get("path")
        if not rel or not (REPO / rel).exists():
            fail(f"{name}: frozen baseline path missing on disk: {rel}")
    elif fb is not True:
        fail(f"{name}: frozen_baseline_preserved is neither true nor a preservation record")
    runs = m.get("runs") or []
    if not runs:
        fail(f"{name}: no runs recorded")
    for entry in runs:
        rid = entry.get("run_id", "?")
        if entry.get("stage") != "full":
            fail(f"{name}/{rid}: stage != full")
        if entry.get("suite_digest") != cur_suite or entry.get("statements_digest") != cur_stmts:
            fail(f"{name}/{rid}: run-level protocol identity broken")
        for field in ("records", "cells", "summary", "provenance"):
            rel = entry.get(field)
            if not rel or not (REPO / rel).exists():
                fail(f"{name}/{rid}: {field} artifact missing on disk: {rel}")
        for field in ("compiler_commit", "harness_commit"):
            v = entry.get(field) or ""
            if len(v) < 7:
                fail(f"{name}/{rid}: {field} missing or too short")
    ok(f"{name}: post-milestone rerun manifest valid (protocol identity to the frozen suite verified)")


# ---------------------------------------------------------------- recompute

def count(rows: list[dict], field: str, pred: Callable[[dict], bool] = lambda r: True) -> int:
    return sum(1 for r in rows if r.get(field) is True and pred(r))


def shasum256(path: Path) -> str:
    return "sha256:" + hashlib.sha256(path.read_bytes()).hexdigest()


_CANON_STATS = None


def _canonical_stats():
    """Lazily import the single canonical statistical definitions from
    benchmarks/controlled_experiment.py (wilson_ci_95, mcnemar_exact_p).

    An import failure is an explicit report-generation failure: there is no
    fallback and no silent degradation. (Erratum 2026-12-09: this import used
    to fail silently and the renderer fell back to [0-0] intervals.)
    """
    global _CANON_STATS
    if _CANON_STATS is None:
        try:
            for p in (str(B), str(REPO)):
                if p not in sys.path:
                    sys.path.append(p)
            import controlled_experiment as ce  # type: ignore
            _CANON_STATS = ce
        except Exception as exc:  # noqa: BLE001
            raise RuntimeError(
                "cannot import canonical statistics (wilson_ci_95, mcnemar_exact_p) "
                f"from benchmarks/controlled_experiment.py: {exc!r}; report generation "
                "cannot proceed without valid confidence intervals"
            ) from exc
    return _CANON_STATS


def _wilson(k: int, n: int) -> list[float]:
    """95% Wilson score confidence interval for k/n, in percent.

    Single documented statistical definition: benchmarks/controlled_experiment.py
    ::wilson_ci_95 (z = 1.959963984540054, clamped to [0, 1]); this boundary
    validates inputs and converts to percentages rounded to one decimal.
    Invalid denominators (n <= 0) or counts outside [0, n] raise ValueError;
    a broken canonical import raises RuntimeError. Nothing returns None and
    nothing falls back to a degenerate zero-width interval.
    """
    if (
        isinstance(k, bool) or isinstance(n, bool)
        or not isinstance(k, int) or not isinstance(n, int)
    ):
        raise ValueError(f"Wilson CI requires integer k, n; got k={k!r}, n={n!r}")
    if n <= 0:
        raise ValueError(f"Wilson CI requires a positive denominator; got n={n}")
    if k < 0 or k > n:
        raise ValueError(f"Wilson CI requires 0 <= k <= n; got k={k}, n={n}")
    lo, hi = _canonical_stats().wilson_ci_95(k, n)
    return [round(100.0 * lo, 1), round(100.0 * hi, 1)]


def _ci_valid(ci: Any) -> bool:
    """A rendered CI must be an ordered pair of percentages within [0, 100]."""
    return (
        isinstance(ci, list)
        and len(ci) == 2
        and all(isinstance(x, (int, float)) and not isinstance(x, bool) for x in ci)
        and 0.0 <= ci[0] <= ci[1] <= 100.0
    )


def recompute_suite_v1_run(entry: dict, label: str = "round07") -> dict:
    """Recompute one suite-v1 run from RAW rows; cross-check the runner's own
    cells.jsonl aggregation field-by-field. Any mismatch is a consistency failure."""
    rid = entry.get("run_id", "?")
    rows = [
        json.loads(line)
        for line in (REPO / entry["records"]).read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    cells: dict[tuple[str, str, str], dict[str, Any]] = {}
    fams: dict[str, str] = {}
    for r in rows:
        key = (r["model"], r["arm"], r["id"])
        c = cells.setdefault(
            key,
            {
                "model": r["model"], "arm": r["arm"], "id": r["id"],
                "attempts": 0, "first_pass": False, "verified": False,
                "certified_statement": False, "comparable_certified": False,
                "input_tokens": 0, "output_tokens": 0, "total_tokens": 0,
                "inference_s": 0.0, "compile_s": 0.0,
                "api_error": False, "stmt_check_disagreement": False,
                "final_failure_category": None,
            },
        )
        c["attempts"] += 1
        fams[r["id"]] = r["family"]
        o = r["outcome"]
        for f in ("first_pass", "verified", "certified_statement", "comparable_certified"):
            c[f] = c[f] or bool(o[f])
        resp = r["response"]
        c["input_tokens"] += int(resp["prompt_eval_count"])
        c["output_tokens"] += int(resp["eval_count"])
        c["total_tokens"] += int(resp["prompt_eval_count"]) + int(resp["eval_count"])
        c["inference_s"] += float(resp["wall_s"])
        c["compile_s"] += float(r.get("compile_s") or (r.get("kernel") or {}).get("compile_s") or 0.0)
        c["api_error"] = c["api_error"] or bool(resp["error"])
        if (r.get("morph") or {}).get("stmt_check_disagreement"):
            c["stmt_check_disagreement"] = True
        if not o["verified"]:
            c["final_failure_category"] = o["failure_category"]
    runner_cells = [
        json.loads(line)
        for line in (REPO / entry["cells"]).read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    rc_map = {(c["model"], c["arm"], c["id"]): c for c in runner_cells}
    for key, c in cells.items():
        rc = rc_map.get(key)
        if rc is None:
            fail(f"{label} {rid}: cell {key} present in rows but missing from runner cells.jsonl")
            continue
        for f in ("attempts", "input_tokens", "output_tokens", "total_tokens"):
            if int(c[f]) != int(rc.get(f, -1)):
                fail(f"{label} {rid}: cell {key} field {f}: rows-recomputed {c[f]} != runner cells {rc.get(f)}")
        for f in ("inference_s", "compile_s"):
            # The runner stores these rounded to 3 decimals in cells.jsonl.
            if abs(round(float(c[f]), 3) - round(float(rc.get(f, -1.0)), 3)) > 1e-6:
                fail(f"{label} {rid}: cell {key} field {f}: rows-recomputed {c[f]} != runner cells {rc.get(f)}")
        for f in ("first_pass", "verified", "certified_statement", "comparable_certified", "api_error"):
            if bool(c[f]) != bool(rc.get(f)):
                fail(f"{label} {rid}: cell {key} field {f}: rows-recomputed {c[f]} != runner cells {rc.get(f)}")
    for key in rc_map:
        if key not in cells:
            fail(f"{label} {rid}: cell {key} present in runner cells.jsonl but missing from rows")
    models: dict[str, dict[str, Any]] = {}
    for c in cells.values():
        m = models.setdefault(c["model"], {"n": 0, "arms": {}})
        m["n"] += 1
        a = m["arms"].setdefault(
            c["arm"],
            {"n": 0, "first_pass_k": 0, "verified_k": 0, "certified_k": 0,
             "comparable_k": 0, "total_tokens": 0, "attempts": 0,
             "inference_s": 0.0, "compile_s": 0.0, "failures": {}},
        )
        a["n"] += 1
        a["first_pass_k"] += int(bool(c["first_pass"]))
        a["verified_k"] += int(bool(c["verified"]))
        a["certified_k"] += int(bool(c["certified_statement"]))
        a["comparable_k"] += int(bool(c["comparable_certified"]))
        a["total_tokens"] += int(c["total_tokens"])
        a["attempts"] += int(c["attempts"])
        a["inference_s"] += float(c["inference_s"])
        a["compile_s"] += float(c["compile_s"])
        fc = c["final_failure_category"]
        if fc and not c["verified"]:
            a["failures"][fc] = a["failures"].get(fc, 0) + 1
    for m in models.values():
        for a in m["arms"].values():
            # An arm with n == 0 was not run: no interval is defined and the
            # renderer skips it. Any other CI defect raises and aborts report
            # generation (erratum 2026-12-09: no silent [0-0] fallback).
            a["verified_ci95"] = _wilson(a["verified_k"], a["n"]) if a["n"] else None
            a["comparable_ci95"] = _wilson(a["comparable_k"], a["n"]) if a["n"] else None
    scaling: dict[str, dict[str, Any]] = {}
    for tag, m in models.items():
        arms = m["arms"]

        def pv(arm_name: str) -> float | None:
            a = arms.get(arm_name)
            return round(100.0 * a["verified_k"] / a["n"], 1) if a and a["n"] else None

        def delta(x: float | None, y: float | None) -> float | None:
            return round(x - y, 1) if x is not None and y is not None else None

        scaling[tag] = {
            "C_minus_A": delta(pv("C_morph_python"), pv("A_direct_lean")),
            "E_minus_A": delta(pv("E_morph_discourse"), pv("A_direct_lean")),
            "C_minus_B": delta(pv("C_morph_python"), pv("B_assisted_lean")),
            "E_minus_B": delta(pv("E_morph_discourse"), pv("B_assisted_lean")),
        }
    gate = load_json(REPO / entry["gate"]) if entry.get("gate") else None
    if gate is None:
        # The full stage does not write gate.json (the runner's integrity gate
        # is pilot-only). Recompute the same criteria from the raw cells so a
        # missing pilot gate is never mislabeled as FAILED.
        api_err = sum(1 for c in cells.values() if c["api_error"])
        unclassified = sum(
            1 for c in cells.values() if not c["verified"] and not c["final_failure_category"]
        )
        expected = int(entry.get("problems_n", 0)) * len(entry.get("models", [])) * len(entry.get("arms", []))
        gate = {
            "passed": api_err == 0 and unclassified == 0 and expected == len(cells),
            "derived_from_raw_rows": True,
            "api_errors": api_err,
            "unclassified_failures": unclassified,
            "expected_cells": expected,
            "present_cells": len(cells),
            "criteria": "pilot-gate criteria recomputed from raw rows (full stage writes no gate.json)",
        }
    verified_ids: dict[str, dict[str, list[str]]] = {}
    for c in cells.values():
        if c["verified"]:
            verified_ids.setdefault(c["model"], {}).setdefault(c["arm"], []).append(c["id"])
    for arms_ids in verified_ids.values():
        for ids in arms_ids.values():
            ids.sort()
    return {
        "run_id": rid,
        "stage": entry.get("stage"),
        "suite_id": entry.get("suite_id"),
        "compiler_commit": entry.get("compiler_commit"),
        "harness_commit": entry.get("harness_commit"),
        "utc": entry.get("utc"),
        "wall_total_s": entry.get("wall_total_s"),
        "n_cells": len(cells),
        "api_errors": sum(1 for c in cells.values() if c["api_error"]),
        "disagreements": sum(1 for c in cells.values() if c["stmt_check_disagreement"]),
        "models": models,
        "scaling": scaling,
        "verified_ids": verified_ids,
        "families": fams,
        "gate": gate,
    }


def recompute_round(round_name: str, manifest: dict) -> dict[str, Any]:
    """Recompute every metric a manifest claims, from RAW rows (not summaries)."""
    out: dict[str, Any] = {}
    arts = manifest.get("raw_artifacts", [])
    if round_name == "round02":
        raw = load_json(REPO / arts[0])
        mr, dr = raw.get("morph_results", []), raw.get("direct_lean_results", [])
        out["morph_first_pass_verified"] = count(mr, "first_pass_verified")
        out["morph_verified_after_repair"] = count(mr, "verified_after_repair")
        out["morph_statement_preserved"] = count(mr, "statement_preserved")
        out["morph_n"] = len(mr)
        out["direct_first_pass_verified"] = count(dr, "first_pass_verified")
        out["direct_verified"] = count(dr, "verified_after_repair")
        out["direct_n"] = len(dr)
    elif round_name == "round03":
        raw = load_json(REPO / arts[0])
        for entry in raw.get("models", []):
            tag = entry.get("model")
            out[tag] = {}
            for arm, rows in entry.get("arms", {}).items():
                out[tag][arm] = {
                    "n": len(rows),
                    "first_pass": count(rows, "first_pass"),
                    "verified": count(rows, "verified"),
                    "certified_statement": count(rows, "certified_statement"),
                    "held_out_verified": count(rows, "verified", lambda r: r.get("held_out") is True),
                    "held_out_n": sum(1 for r in rows if r.get("held_out") is True),
                    "total_tokens": sum(int(r.get("total_tokens", 0)) for r in rows),
                }
    elif round_name == "round04":
        raw = load_json(REPO / arts[0])
        for tag, entry in raw.get("models", {}).items():
            out[tag] = {}
            for arm, rows in entry.get("arms", {}).items():
                out[tag][arm] = {
                    "n": len(rows),
                    "first_pass": count(rows, "first_pass"),
                    "verified": count(rows, "verified"),
                    "certified_stmt": count(rows, "certified_stmt"),
                    "uncertified_slips": sum(1 for r in rows if r.get("uncertified_slip") is True),
                    "total_tokens": sum(int(r.get("input_tokens", 0)) + int(r.get("output_tokens", 0)) for r in rows),
                }
    elif round_name == "round05":
        raw = load_json(REPO / arts[0])
        overall = raw.get("overall", {})
        armf = raw.get("arm_f_optional_llm_baseline", {})
        out["overall"] = {
            "total_declarations": overall.get("total_declarations"),
            "clean_axioms": overall.get("clean_axioms"),
            "roundtrip_attempted": overall.get("roundtrip_attempted"),
            "roundtrip_verified": overall.get("roundtrip_verified"),
        }
        out["armF"] = {
            "model": armf.get("model"),
            "n": armf.get("n"),
            "certified": armf.get("certified_count"),
            "classical_noted": armf.get("classical_noted_count"),
            "hazards_noted": armf.get("hazards_noted_count"),
            "total_tokens": armf.get("total_tokens"),
        }
    elif round_name == "round06":
        raw = load_json(REPO / arts[0])
        for arm_key, arm_name in (("A_direct_lean", "A_direct_lean"), ("B_morph_python", "B_morph_python"), ("C_morph_discourse", "C_morph_discourse")):
            rows = raw.get("arms", {}).get(arm_key, [])
            out[arm_name] = {
                "n": len(rows),
                "first_pass": count(rows, "first_pass"),
                "verified": count(rows, "verified"),
                "certified": count(rows, "certified_statement"),
                "total_tokens": sum(int(r.get("total_tokens", 0)) for r in rows),
            }
        d = raw.get("arm_d_reverse", [])
        out["D_reverse"] = {
            "declarations": len(d),
            "clean_axioms": sum(1 for r in d if r.get("clean_axioms") is True),
            "derivation_certified": sum(1 for r in d if r.get("derivation_certified") is True),
            "justification_complete": sum(1 for r in d if r.get("justification_complete") is True),
            "status_counts": {},
        }
        for r in d:
            s = r.get("highest_status", "?")
            out["D_reverse"]["status_counts"][s] = out["D_reverse"]["status_counts"].get(s, 0) + 1
        e = raw.get("arm_e_roundtrip", [])
        out["E_roundtrip"] = {
            "n": len(e),
            "roundtrip_verified": sum(1 for r in e if r.get("roundtrip_verified") is True),
        }
        if len(arts) > 1:
            rt = load_json(REPO / arts[1])
            targets = rt.get("targets")
            n_targets = targets if isinstance(targets, int) else len(targets or [])
            out["roundtrip_verification"] = {
                "targets": n_targets,
                "roundtrip_verified": rt.get("roundtrip_verified"),
                "all_verified": rt.get("all_verified"),
            }
    elif round_name == "round07":
        runs = manifest.get("suite_v1_runs", [])
        out["runs"] = {}
        if not runs:
            out["status"] = "in_progress_no_model_runs"
        else:
            out["status"] = "has_runs"
            cur_suite = shasum256(B / "frozen" / "reference_suite_v1.json")
            cur_stmts = shasum256(B / "frozen" / "reference_statements_v1.json")
            for entry in runs:
                rid = entry.get("run_id", "?")
                if entry.get("suite_digest") != cur_suite:
                    fail(
                        f"round07 {rid}: frozen suite digest changed since the run "
                        f"(recorded {entry.get('suite_digest')}, now {cur_suite})"
                    )
                if entry.get("statements_digest") != cur_stmts:
                    fail(
                        f"round07 {rid}: frozen statements digest changed since the run "
                        f"(recorded {entry.get('statements_digest')}, now {cur_stmts})"
                    )
                out["runs"][rid] = recompute_suite_v1_run(entry)
    elif round_name == POST_MILESTONE_KEY:
        runs = manifest.get("runs", [])
        out["runs"] = {}
        cur_suite = shasum256(B / "frozen" / "reference_suite_v1.json")
        cur_stmts = shasum256(B / "frozen" / "reference_statements_v1.json")
        if not runs:
            fail(f"{POST_MILESTONE_KEY}: no runs recorded")
        for entry in runs:
            rid = entry.get("run_id", "?")
            if entry.get("suite_digest") != cur_suite:
                fail(
                    f"{POST_MILESTONE_KEY} {rid}: frozen suite digest changed since the run "
                    f"(recorded {entry.get('suite_digest')}, now {cur_suite})"
                )
            if entry.get("statements_digest") != cur_stmts:
                fail(
                    f"{POST_MILESTONE_KEY} {rid}: frozen statements digest changed since the run "
                    f"(recorded {entry.get('statements_digest')}, now {cur_stmts})"
                )
            out["runs"][rid] = recompute_suite_v1_run(entry, label=f"round08 {rid}")
    else:
        fail(f"{round_name}: no recompute reader implemented")
    return out


def check_claims(round_name: str, manifest: dict, recomputed: dict) -> list[tuple[bool, str]]:
    results = []
    for claim in manifest.get("historical_document_claims", []):
        metric = claim.get("metric")
        expected = claim.get("expected")
        actual: Any = None
        try:
            if round_name == "round02":
                actual = recomputed.get(metric)
            elif round_name in ("round03", "round04"):
                actual = recomputed.get(claim.get("model"), {}).get(claim.get("arm"), {}).get(metric)
            elif round_name == "round05":
                if metric in ("total_declarations", "clean_axioms", "roundtrip_attempted", "roundtrip_verified"):
                    actual = recomputed["overall"].get(metric)
                elif metric == "armF_n":
                    actual = recomputed["armF"]["n"]
                elif metric == "armF_certified":
                    actual = recomputed["armF"]["certified"]
            elif round_name == "round06":
                arm = claim.get("arm")
                if arm in ("A_direct_lean", "B_morph_python", "C_morph_discourse"):
                    actual = recomputed.get(arm, {}).get(metric)
                elif arm == "D_reverse":
                    if metric == "declarations":
                        actual = recomputed["D_reverse"]["declarations"]
                    elif metric == "clean_axioms":
                        actual = recomputed["D_reverse"]["clean_axioms"]
                elif arm == "E_roundtrip":
                    actual = recomputed["E_roundtrip"]["roundtrip_verified"]
                elif metric == "roundtrip_verified":
                    actual = recomputed["roundtrip_verification"]["roundtrip_verified"]
                elif metric == "all_verified":
                    actual = recomputed["roundtrip_verification"]["all_verified"]
            elif round_name == "round07":
                run = recomputed.get("runs", {}).get(claim.get("run_id"), {})
                metric = claim.get("metric")
                model, arm = claim.get("model"), claim.get("arm")
                if metric == "gate_passed":
                    actual = (run.get("gate") or {}).get("passed")
                elif metric == "n_cells":
                    actual = run.get("n_cells")
                elif model and arm:
                    a = ((run.get("models") or {}).get(model) or {}).get("arms", {}).get(arm, {})
                    actual = a.get(
                        {
                            "verified": "verified_k",
                            "certified": "certified_k",
                            "comparable": "comparable_k",
                            "first_pass": "first_pass_k",
                            "n": "n",
                        }.get(metric, metric)
                    )
        except Exception as exc:
            actual = f"resolver error: {exc}"
        good = actual == expected
        label = f"{round_name} claim [{claim.get('source', '?')}] {claim.get('model', '')} {claim.get('arm', '')} {metric}: expected {expected!r}, recomputed {actual!r}"
        results.append((good, label))
    return results


# ---------------------------------------------------------------- SVG charts

def esc(s: str) -> str:
    return str(s).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def grouped_bar_svg(title: str, groups: list[str], series: list[tuple[str, list[float | None]]],
                    width: int = 760, height: int = 380) -> str:
    """Series values are percentages 0-100; None skips a bar. Labels show v/n."""
    pad_l, pad_b, pad_t = 52, 58, 44
    plot_w, plot_h = width - pad_l - 20, height - pad_t - pad_b
    n_groups, n_series = len(groups), len(series)
    group_w = plot_w / max(n_groups, 1)
    bar_w = min(46.0, (group_w * 0.72) / max(n_series, 1))
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" viewBox="0 0 {width} {height}" font-family="Helvetica,Arial,sans-serif">',
        f'<rect width="{width}" height="{height}" fill="white"/>',
        f'<text x="{width/2}" y="24" text-anchor="middle" font-size="15" font-weight="bold">{esc(title)}</text>',
    ]
    for pct in range(0, 101, 25):
        y = pad_t + plot_h * (1 - pct / 100)
        parts.append(f'<line x1="{pad_l}" y1="{y:.1f}" x2="{pad_l + plot_w}" y2="{y:.1f}" stroke="#ddd" stroke-width="1"/>')
        parts.append(f'<text x="{pad_l - 8}" y="{y + 4:.1f}" text-anchor="end" font-size="11" fill="#555">{pct}%</text>')
    for gi, g in enumerate(groups):
        gx = pad_l + gi * group_w + group_w * 0.14
        for si, (sname, vals) in enumerate(series):
            v = vals[gi] if gi < len(vals) else None
            color = MODEL_COLORS.get(sname, DEFAULT_COLOR)
            x = gx + si * (bar_w + 3)
            if v is None:
                parts.append(f'<text x="{x + bar_w/2:.1f}" y="{pad_t + plot_h/2:.1f}" text-anchor="middle" font-size="10" fill="#999">n/a</text>')
                continue
            h = plot_h * v / 100
            y = pad_t + plot_h - h
            parts.append(f'<rect x="{x:.1f}" y="{y:.1f}" width="{bar_w:.1f}" height="{max(h,0.5):.1f}" fill="{color}"/>')
            parts.append(f'<text x="{x + bar_w/2:.1f}" y="{y - 4:.1f}" text-anchor="middle" font-size="10" fill="#333">{v:g}%</text>')
        parts.append(f'<text x="{pad_l + gi * group_w + group_w/2:.1f}" y="{pad_t + plot_h + 18}" text-anchor="middle" font-size="11">{esc(g)}</text>')
    parts.append(f'<line x1="{pad_l}" y1="{pad_t + plot_h}" x2="{pad_l + plot_w}" y2="{pad_t + plot_h}" stroke="#333" stroke-width="1.5"/>')
    lx = pad_l
    for sname, _ in series:
        color = MODEL_COLORS.get(sname, DEFAULT_COLOR)
        parts.append(f'<rect x="{lx}" y="{height - 22}" width="12" height="12" fill="{color}"/>')
        parts.append(f'<text x="{lx + 16}" y="{height - 12}" font-size="11">{esc(sname)}</text>')
        lx += 24 + 7.2 * len(sname)
    parts.append("</svg>")
    return "\n".join(parts)


def pct(v: float | None, n: int | None) -> float | None:
    if v is None or not n:
        return None
    return round(100.0 * v / n, 1)


def charts_for_rounds(recomputed: dict[str, dict]) -> list[tuple[str, Path]]:
    PLOTS.mkdir(parents=True, exist_ok=True)
    written: list[tuple[str, Path]] = []

    r2 = recomputed.get("round02")
    if r2:
        groups = ["MORPH", "Direct Lean"]
        series = [("llama3.1:8b", [pct(r2["morph_verified_after_repair"], r2["morph_n"]), pct(r2["direct_verified"], r2["direct_n"])])]
        svg = grouped_bar_svg("Round 2 — verified after repair (llama3.1:8b, N=8, no seed pinning)", groups, series)
        p = PLOTS / "round02_verified.svg"; p.write_text(svg); written.append(("round02", p))

    r3 = recomputed.get("round03")
    if r3:
        arms = ["A_direct_lean", "B_morph", "C_assisted_lean"]
        tags = [t for t in ("llama3.1:8b", "qwen3.5:9b") if t in r3]
        series = [(t, [pct(r3[t][a]["verified"], r3[t][a]["n"]) for a in arms]) for t in tags]
        svg = grouped_bar_svg("Round 3 — kernel-verified (N=40 per arm, temp 0.1, seed 42)", arms, series, width=820)
        p = PLOTS / "round03_verified.svg"; p.write_text(svg); written.append(("round03", p))

    r4 = recomputed.get("round04")
    if r4:
        arms = ["A_direct_lean", "B_assisted_lean", "C_morph_r3_fullspec", "D_morph_r4_compact", "E_morph_r4_discourse", "F_morph_r4_unopt", "G_morph_r4_uncertified"]
        tags = [t for t in ("qwen3.5:9b", "llama3.1:8b") if t in r4]
        series = [(t, [pct(r4[t][a]["verified"], r4[t][a]["n"]) for a in arms]) for t in tags]
        svg = grouped_bar_svg("Round 4 — kernel-verified on fresh held-out set (N=20 per arm)", arms, series, width=980)
        p = PLOTS / "round04_verified.svg"; p.write_text(svg); written.append(("round04", p))

    r5 = recomputed.get("round05")
    if r5 and r5.get("armF"):
        af = r5["armF"]
        series = [(af["model"], [pct(af["certified"], af["n"])])]
        svg = grouped_bar_svg(f"Round 5 — Arm F narrative baseline, certified (N={af['n']}, deterministic arms excluded)", ["Arm F (LLM)"], series, width=420)
        p = PLOTS / "round05_armF_certified.svg"; p.write_text(svg); written.append(("round05", p))

    r6 = recomputed.get("round06")
    if r6:
        arms = ["A_direct_lean", "B_morph_python", "C_morph_discourse"]
        series = [("qwen4:35b-a3b-nvfp4", [pct(r6[a]["verified"], r6[a]["n"]) for a in arms])]
        svg = grouped_bar_svg("Round 6 — kernel-verified (qwen4:35b-a3b-nvfp4, N=10; arms D/E deterministic, not shown)", arms, series, width=560)
        p = PLOTS / "round06_verified.svg"; p.write_text(svg); written.append(("round06", p))

    r7 = recomputed.get("round07")
    if r7 and r7.get("runs"):
        for rid, run in r7["runs"].items():
            arms = ["A_direct_lean", "B_assisted_lean", "C_morph_python", "E_morph_discourse"]
            tags = [t for t in ("llama3.1:8b", "qwen3.5:9b", "qwen3.5:4b") if t in run["models"]]
            series = [
                (
                    t,
                    [
                        pct(run["models"][t]["arms"].get(a, {}).get("verified_k"),
                            run["models"][t]["arms"].get(a, {}).get("n"))
                        for a in arms
                    ],
                )
                for t in tags
            ]
            svg = grouped_bar_svg(
                f"Round 7 {rid} - kernel-verified by arm (stage {run['stage']}, {run['n_cells']} cells)",
                arms, series, width=980,
            )
            p = PLOTS / f"round07_{rid}.svg"; p.write_text(svg); written.append((f"round07:{rid}", p))

    r8 = recomputed.get(POST_MILESTONE_KEY)
    r7c = recomputed.get("round07")
    if r8 and r8.get("runs") and (r7c or {}).get("runs", {}).get("baseline_full"):
        frozen = r7c["runs"]["baseline_full"]
        for rid, run in r8["runs"].items():
            if run.get("stage") != "full":
                continue
            arms = ["A_direct_lean", "B_assisted_lean", "C_morph_python", "E_morph_discourse"]
            groups: list[str] = []
            frozen_vals: list[float | None] = []
            rerun_vals: list[float | None] = []
            for tag in ("llama3.1:8b", "qwen3.5:9b", "qwen3.5:4b"):
                fm = (frozen.get("models") or {}).get(tag)
                rm = run["models"].get(tag)
                if not fm or not rm:
                    continue
                for arm in arms:
                    fa, ra = fm["arms"].get(arm), rm["arms"].get(arm)
                    if not fa or not ra or not fa["n"] or not ra["n"]:
                        continue
                    groups.append(f"{tag}-{arm[0]}")
                    frozen_vals.append(pct(fa["verified_k"], fa["n"]))
                    rerun_vals.append(pct(ra["verified_k"], ra["n"]))
            svg = grouped_bar_svg(
                "Round 8 - post-milestone rerun vs frozen baseline, kernel-verified % (40 problems, 3 models, 4 arms)",
                groups,
                [("frozen (Round 7)", frozen_vals), ("rerun (Round 8)", rerun_vals)],
                width=1180,
            )
            p = PLOTS / f"round08_{rid}_longitudinal.svg"
            p.write_text(svg)
            written.append((f"{POST_MILESTONE_KEY}:{rid}", p))

    return written


def complementarity_section(rid: str, run: dict) -> list[str]:
    """Post-hoc descriptive paired-success complementarity analysis.

    Reconstructs the per-problem kernel-verified success sets of the assisted
    Lean arm (B) and the MORPH discourse arm (E) from a full-stage suite-v1
    run's raw records, and reports the paired contingency structure, observed
    costs, and the verification-criteria distinction. Descriptive only: no
    new inference, no executed routing policy, no significance claim. The
    union of the two success sets is reported strictly as a post-hoc oracle
    union, never as a demonstrated adaptive-routing rate.
    """
    models = run.get("models") or {}
    all_vids = run.get("verified_ids") or {}
    fams = run.get("families") or {}
    summaries: list[str] = []
    focus: list[str] = []
    out = [
        "",
        "### Complementary Proof Pathways and the Oracle Routing Ceiling",
        "",
        f"Post-hoc **descriptive** analysis of the existing `{rid}` raw records "
        "(added 2026-12-09; no new inference was run and no routing policy was "
        "executed). Success sets are per-problem kernel-verified sets "
        "reconstructed from `rows.jsonl` and cross-checked field-by-field "
        "against the runner's `cells.jsonl` by this generator.",
        "",
    ]

    def famdist(ids) -> str:
        d: dict[str, int] = {}
        for i in sorted(ids):
            key = fams.get(i, "?")
            d[key] = d.get(key, 0) + 1
        return ", ".join(f"{k}×{v}" for k, v in sorted(d.items(), key=lambda kv: (-kv[1], kv[0]))) or "—"

    for tag in ("qwen3.5:9b", "llama3.1:8b", "qwen3.5:4b"):
        m = models.get(tag)
        if not m:
            continue
        arms = m.get("arms") or {}
        b, e = arms.get("B_assisted_lean"), arms.get("E_morph_discourse")
        if not b or not e or not b.get("n") or not e.get("n") or b["n"] != e["n"]:
            continue
        n = int(b["n"])
        vids = all_vids.get(tag) or {}
        bset = set(vids.get("B_assisted_lean", []))
        eset = set(vids.get("E_morph_discourse", []))
        both, bonly, eonly = bset & eset, bset - eset, eset - bset
        neither = n - len(bset | eset)
        union_n = len(bset | eset)
        if tag != "qwen3.5:9b":
            summaries.append(
                f"- `{tag}` (descriptive): B {len(bset)}/{n}, E {len(eset)}/{n}, "
                f"both {len(both)}, B-only {len(bonly)}, E-only {len(eonly)}, "
                f"neither {neither}, post-hoc oracle union {union_n}/{n}."
            )
            continue
        lo_b, hi_b = _wilson(len(bset), n)
        lo_e, hi_e = _wilson(len(eset), n)
        lo_u, hi_u = _wilson(union_n, n)
        p_mc = float(_canonical_stats().mcnemar_exact_p(len(bonly), len(eonly)))
        focus += [
            f"For `{tag}` (N={n}), the two arms have identical marginal verified "
            "rates but substantially different problem-level success sets:",
            "",
            "| | E succeeds | E fails |",
            "|---|---:|---:|",
            f"| B succeeds | {len(both)} | {len(bonly)} |",
            f"| B fails | {len(eonly)} | {neither} |",
            "",
            f"- B success: {len(bset)}/{n} ({100.0 * len(bset) / n:.1f}%, 95% Wilson [{lo_b:.1f}–{hi_b:.1f}]).",
            f"- E success: {len(eset)}/{n} ({100.0 * len(eset) / n:.1f}%, 95% Wilson [{lo_e:.1f}–{hi_e:.1f}]).",
            f"- Intersection: {len(both)}/{n}. B-only success: {len(bonly)}/{n}. E-only success: {len(eonly)}/{n}. Neither: {neither}/{n}.",
            f"- Union: **{union_n}/{n}** ({100.0 * union_n / n:.1f}%, 95% Wilson [{lo_u:.1f}–{hi_u:.1f}]) — a **post-hoc oracle union**: an upper bound attainable only by running both arms on every problem, or by knowing the outcomes in advance. It is **not** an experimentally demonstrated adaptive-routing success rate.",
            f"- Paired structure: {len(bonly)} B-only vs {len(eonly)} E-only discordant problems; exact two-sided McNemar p = {p_mc:g}. The observed overlap ({len(both)}) sits near the independence expectation ({len(bset) * len(eset) / n:g}); this is descriptive, with no significance claim in either direction.",
            f"- Observed family composition — both: {famdist(both)}; B-only: {famdist(bonly)}; E-only: {famdist(eonly)}.",
            f"- Observed cost (summed over all attempts) — B: {b['attempts']} attempts, {b['total_tokens']} tokens, inference {b['inference_s']:.1f} s, compile {b['compile_s']:.1f} s; E: {e['attempts']} attempts, {e['total_tokens']} tokens, inference {e['inference_s']:.1f} s, compile {e['compile_s']:.1f} s.",
            f"- Realizing the union without an oracle requires running both arms per problem: {b['total_tokens'] + e['total_tokens']} tokens and {b['inference_s'] + e['inference_s']:.1f} s of summed inference on this suite. Sequential fallback after a failed independent verification is bounded by that sum and saves cost only when the first arm succeeds.",
            "",
            "**Verification-criteria distinction.** Arm B's `verified` count is Lean kernel acceptance of the model's raw Lean source plus the independent audit (axiom policy, forbidden tokens/axioms); direct arms carry no MORPH pipeline certification (`certified_statement` is structurally false for them), and statement preservation is recorded separately by the external equivalence checker (`comparable_certified`: "
            f"{b['comparable_k']}/{n} for B). Arm E's `verified` count is kernel acceptance through the MORPH pipeline (PROVED status); `certified_statement` ({e['certified_k']}/{n}) additionally requires MORPH semantic certification and statement-equivalence certification, and `comparable_certified` ({e['comparable_k']}/{n}) adds the same external checker. Identical marginals therefore do not imply identical criteria: E's verified cells additionally carry MORPH pipeline certification ({e['certified_k']}/{n} observed), which B's verified cells lack by construction.",
            "",
            "**Proposed follow-ups (not observed in this run).**",
            "",
            "1. Pre-inference route selection: a frozen deterministic policy mapping problem features (family, statement syntax) to one arm, evaluated on held-out problems with the compiler frozen.",
            "2. Sequential fallback: run one arm; on independent-verification failure, run the other. Worst-case cost is the summed cost above; expected cost depends on the unknown policy.",
            "3. Learned route selection: would require a training/held-out split and risks benchmark contamination if tuned on this suite.",
            "4. Held-out routing evaluation: the only way to convert the "
            f"{union_n}/{n} post-hoc oracle union into a demonstrated operational rate.",
            "",
            f"No claim is made here of {100.0 * union_n / n:.0f}% operational performance or of any statistically established routing gain. The marginals are indistinguishable (McNemar p = {p_mc:g}) while the success sets differ substantially: the complementarity is in *which* problems each arm solves, not in *how many*.",
        ]
    if summaries:
        out += summaries + [""]
    if focus:
        out += focus + [""]
    return out


def longitudinal_rerun_section(recomputed: dict, charts: list[tuple[str, Path]]) -> list[str]:
    """Round 8 post-milestone longitudinal comparison.

    Frozen Round 7 baseline_full vs the post-milestone rerun of the same
    frozen suite, per model x arm, recomputed from raw rows only. Protocol
    identity (suite digest, statements digest, 40 problem IDs, prompts,
    sampling controls) is enforced by the runner and re-validated by
    validate_post_milestone_manifest / recompute_round. Arms D/F were not run
    and are reported as pending, never as placeholder numbers. This is a
    longitudinal comparison on the frozen development suite -- NOT a held-out
    evaluation.
    """
    r7 = (recomputed.get("round07") or {}).get("runs") or {}
    frozen = r7.get("baseline_full")
    r8_runs = (recomputed.get(POST_MILESTONE_KEY) or {}).get("runs") or {}
    if not r8_runs:
        return []
    if not frozen:
        fail("round08: frozen round07 baseline_full run missing; longitudinal comparison cannot be produced")
        return []
    arms = ("A_direct_lean", "B_assisted_lean", "C_morph_python", "E_morph_discourse")
    stats = _canonical_stats()
    out = ["", "## 5. Post-milestone longitudinal rerun (Round 8)", "",
           "Frozen Round 7 `baseline_full` (compiler `" + (frozen.get("compiler_commit") or "?")[:7]
           + "`) vs the post-milestone rerun of the same frozen suite. Same 40 problem IDs, same frozen "
           "suite/statements digests, same prompts and sampling controls; the rerun harness imports the "
           "frozen runner module verbatim. Arms D/F remain pending (blocked in the frozen suite) and were "
           "not run: no placeholder numbers exist.",
           "",
           "**This is a longitudinal comparison on the frozen development suite, not a held-out evaluation.** "
           "The frozen suite was used during compiler development (Rounds 7-8); an independent held-out "
           "evaluation would require newly frozen problems.",
           ""]
    for rid, run in r8_runs.items():
        if run.get("stage") != "full":
            continue
        gate = run.get("gate") or {}
        gate_str = "**PASSED**" if gate.get("passed") else "**FAILED**"
        if gate.get("derived_from_raw_rows"):
            gate_str += " (derived from raw rows)"
        out += [
            f"### Rerun `{rid}`",
            "",
            f"- Executed {run.get('utc')} - compiler `{(run.get('compiler_commit') or '?')[:7]}` - "
            f"harness `{(run.get('harness_commit') or '?')[:7]}` - {run['n_cells']} cells - wall "
            f"{run.get('wall_total_s')} s (frozen: {frozen.get('wall_total_s')} s)",
            f"- Integrity gate: {gate_str} - api-error cells: {run['api_errors']} - statement-check "
            f"disagreements: {run['disagreements']}",
            "",
            "| Model | Arm | Frozen verified | Rerun verified [95% CI] | Delta (pp) | McNemar b/c | exact p "
            "| Certified f-r | Comparable-cert f-r | Tokens f-r | Inference s f-r |",
            "|---|---|---|---|---|---|---|---|---|---|---|",
        ]
        fvids = frozen.get("verified_ids") or {}
        rvids = run.get("verified_ids") or {}
        for tag in ("llama3.1:8b", "qwen3.5:9b", "qwen3.5:4b"):
            fm = (frozen.get("models") or {}).get(tag)
            rm = run["models"].get(tag)
            if not fm or not rm:
                continue
            for arm in arms:
                fa, ra = fm["arms"].get(arm), rm["arms"].get(arm)
                if not fa or not ra or not fa["n"] or not ra["n"]:
                    continue
                fset = set((fvids.get(tag) or {}).get(arm, []))
                rset = set((rvids.get(tag) or {}).get(arm, []))
                b_frozen_only = len(fset - rset)
                c_rerun_only = len(rset - fset)
                p_mc = float(stats.mcnemar_exact_p(b_frozen_only, c_rerun_only))
                pf = 100.0 * fa["verified_k"] / fa["n"]
                pr = 100.0 * ra["verified_k"] / ra["n"]
                ci = ra.get("verified_ci95")
                if not _ci_valid(ci):
                    fail(
                        f"round08 {rid}: {tag}/{arm}: missing or invalid 95% Wilson CI for "
                        f"{ra['verified_k']}/{ra['n']}; refusing to render an interval"
                    )
                    continue
                out.append(
                    f"| `{tag}` | {arm} | {fa['verified_k']}/{fa['n']} ({pf:.1f}%) "
                    f"| {ra['verified_k']}/{ra['n']} ({pr:.1f}%, [{ci[0]:.1f}-{ci[1]:.1f}]) "
                    f"| {pr - pf:+.1f} | {b_frozen_only}/{c_rerun_only} | {p_mc:g} "
                    f"| {fa['certified_k']}-{ra['certified_k']} | {fa['comparable_k']}-{ra['comparable_k']} "
                    f"| {fa['total_tokens']}-{ra['total_tokens']} | {fa['inference_s']:.1f}-{ra['inference_s']:.1f} |"
                )
        f_tok = sum(a["total_tokens"] for m in (frozen.get("models") or {}).values() for a in m["arms"].values())
        r_tok = sum(a["total_tokens"] for m in run["models"].values() for a in m["arms"].values())
        out += [
            "",
            f"- Run-level tokens: frozen {f_tok} - rerun {r_tok}. Wall clock: "
            f"{frozen.get('wall_total_s')} s - {run.get('wall_total_s')} s.",
            "- McNemar convention: b = problems kernel-verified in the frozen baseline but not in the "
            "rerun; c = verified in the rerun but not in the frozen baseline. Exact two-sided binomial p "
            "from the canonical `mcnemar_exact_p`. n = 40 per cell: small-sample pilot; no statistical "
            "superiority claim is made from these deltas.",
            "- `Certified f-r` and `Comparable-cert f-r` report the independently certified "
            "statement-preservation counts (frozen - rerun) per cell; direct arms carry no MORPH pipeline "
            "certification by construction.",
            "- The B-vs-E complementarity analysis (post-hoc oracle union) of the frozen baseline remains "
            "in section 4; the same descriptive analysis can be recomputed on the rerun records but is not "
            "the headline of this round.",
        ]
        chart = next((p for name, p in charts if name == f"{POST_MILESTONE_KEY}:{rid}"), None)
        if chart:
            rel = "../" + str(chart.relative_to(REPO))
            out += ["", f"![{rid} longitudinal]({rel})", ""]
    return out


# ---------------------------------------------------------------- tables

def fmt_arm_table(round_name: str, rec: dict) -> str:
    lines = []
    if round_name == "round02":
        lines += ["| Arm | Model | N | First pass | Verified | Statement preserved |",
                  "|---|---|---|---|---|---|",
                  f"| MORPH | llama3.1:8b | {rec['morph_n']} | {rec['morph_first_pass_verified']} | {rec['morph_verified_after_repair']} | {rec['morph_statement_preserved']} |",
                  f"| Direct Lean | llama3.1:8b | {rec['direct_n']} | {rec['direct_first_pass_verified']} | {rec['direct_verified']} | n/a (no statement certificate possible) |"]
    elif round_name in ("round03", "round04"):
        lines += ["| Arm | Model | N | First pass | Verified | Certified stmt | Tokens (in+out) |",
                  "|---|---|---|---|---|---|---|"]
        for tag in sorted(rec):
            for arm in rec[tag]:
                d = rec[tag][arm]
                lines.append(f"| {arm} | {tag} | {d['n']} | {d['first_pass']} | {d['verified']} | {d.get('certified_statement', d.get('certified_stmt', 'n/a'))} | {d.get('total_tokens', 'n/a')} |")
        if round_name == "round03":
            lines += ["", "Held-out subset (15 of 40, historical labels):"]
            for tag in sorted(rec):
                for arm in rec[tag]:
                    d = rec[tag][arm]
                    lines.append(f"- {tag} / {arm}: {d['held_out_verified']}/{d['held_out_n']} held-out verified")
    elif round_name == "round05":
        o, af = rec["overall"], rec["armF"]
        lines += ["| Component | Value |", "|---|---|",
                  f"| Deterministic declarations (arms A-E, zero LLM) | {o['total_declarations']} |",
                  f"| Clean axioms | {o['clean_axioms']}/{o['total_declarations']} |",
                  f"| Round-trip verified (zero LLM) | {o['roundtrip_verified']}/{o['roundtrip_attempted']} |",
                  f"| Arm F model (narrative baseline, strictly separated) | {af['model']} |",
                  f"| Arm F declarations | {af['n']} |",
                  f"| Arm F certified | {af['certified']}/{af['n']} |",
                  f"| Arm F tokens | {af['total_tokens']} |"]
    elif round_name == "round06":
        lines += ["| Arm | Model | N | First pass | Verified | Certified stmt | Tokens (in+out) |",
                  "|---|---|---|---|---|---|---|"]
        for arm in ("A_direct_lean", "B_morph_python", "C_morph_discourse"):
            d = rec[arm]
            lines.append(f"| {arm} | qwen4:35b-a3b-nvfp4 | {d['n']} | {d['first_pass']} | {d['verified']} | {d['certified'] if arm != 'A_direct_lean' else 'n/a (no statement certificate possible)'} | {d['total_tokens']} |")
        d, e = rec["D_reverse"], rec["E_roundtrip"]
        sc = ", ".join(f"{k}: {v}" for k, v in sorted(d["status_counts"].items()))
        lines += ["", f"- Arm D (deterministic reverse, zero LLM): {d['declarations']} declarations; clean axioms {d['clean_axioms']}/{d['declarations']}; derivation_certified {d['derivation_certified']}; justification_complete {d['justification_complete']}; statuses: {sc}",
                  f"- Arm E (deterministic round-trip of arm-B, zero LLM): {e['roundtrip_verified']}/{e['n']} ROUND_TRIP_VERIFIED"]
        if "roundtrip_verification" in rec:
            rt = rec["roundtrip_verification"]
            lines.append(f"- Frozen round-trip verification: {rt['roundtrip_verified']}/{rt['targets']} all_verified={rt['all_verified']}")
    return "\n".join(lines)


def longitudinal_delta_table(recomputed: dict) -> str:
    """Same-model, same-round MORPH minus direct deltas (computed, never hand-written)."""
    lines = ["| Round | Model | MORPH arm | Direct arm | Verified delta (pp) |", "|---|---|---|---|---|"]
    pairs = [("round03", "B_morph", "A_direct_lean"), ("round04", "E_morph_r4_discourse", "A_direct_lean"), ("round04", "C_morph_r3_fullspec", "A_direct_lean"), ("round06", "B_morph_python", "A_direct_lean")]
    for rnd, morph_arm, direct_arm in pairs:
        rec = recomputed.get(rnd)
        if not rec:
            continue
        if rnd in ("round03", "round04"):
            for tag in sorted(rec):
                if morph_arm in rec[tag] and direct_arm in rec[tag]:
                    dm = rec[tag][morph_arm]; dd = rec[tag][direct_arm]
                    pm, pd = pct(dm["verified"], dm["n"]), pct(dd["verified"], dd["n"])
                    delta = round(pm - pd, 1) if pm is not None and pd is not None else None
                    lines.append(f"| {rnd} | {tag} | {morph_arm} ({pm:g}%) | {direct_arm} ({pd:g}%) | {delta:+g} |" if delta is not None else f"| {rnd} | {tag} | {morph_arm} | {direct_arm} | n/a |")
        elif rnd == "round06":
            dm, dd = rec[morph_arm], rec[direct_arm]
            pm, pd = pct(dm["verified"], dm["n"]), pct(dd["verified"], dd["n"])
            lines.append(f"| {rnd} | qwen4:35b-a3b-nvfp4 | {morph_arm} ({pm:g}%) | {direct_arm} ({pd:g}%) | {round(pm - pd, 1):+g} |")
    r7 = recomputed.get("round07")
    if r7 and r7.get("runs"):
        rid = list(r7["runs"])[-1]
        run = r7["runs"][rid]
        for tag in ("llama3.1:8b", "qwen3.5:9b", "qwen3.5:4b"):
            m = run["models"].get(tag)
            if not m:
                continue
            for morph_arm in ("C_morph_python", "E_morph_discourse"):
                dm, dd = m["arms"].get(morph_arm), m["arms"].get("A_direct_lean")
                if not dm or not dd:
                    continue
                pm, pd = pct(dm["verified_k"], dm["n"]), pct(dd["verified_k"], dd["n"])
                if pm is not None and pd is not None:
                    lines.append(
                        f"| {rid} | {tag} | {morph_arm} ({pm:g}%) | A_direct_lean ({pd:g}%) | {round(pm - pd, 1):+g} |"
                    )
    return "\n".join(lines)


# ---------------------------------------------------------------- generators

def generate_small_model_results(recomputed: dict, manifests: dict, models: dict, suite: dict, charts: list[tuple[str, Path]]) -> str:
    out = ["# MORPH Small-Model Benchmark Results (AUTO-GENERATED)",
           "",
           "> Generated by `benchmarks/scripts/report_benchmarks.py` from machine-readable records only.",
           "> **Do not edit by hand.** Regenerate: `python3 benchmarks/scripts/report_benchmarks.py`.",
           "> Policy: Permanent Small-Model Benchmark Policy (Round 7). Headline numbers exist only here and in the README auto-generated section.",
           ""]
    out += ["## 1. Model provenance (installed benchmark subjects)",
            "",
            "| Model tag | Role | Parameters | Quantization | Installed | Rounds used |",
            "|---|---|---|---|---|---|"]
    for m in models["models"]:
        params = m.get("parameters_total_b")
        pstr = f"{params}B" if params else "not measured"
        out.append(f"| `{m['tag']}` | {m['role']} | {pstr} | {m.get('quantization') or 'n/r'} | {'yes' if m['installed'] else '**NO**'} | {', '.join(str(r) for r in m['used_in_rounds']) or '—'} |")
    out += ["", "Full provenance (digests, config digests, contexts, backends, sampling): `benchmarks/models.json` and `docs/MODEL_PROVENANCE.md`.",
            "",
            "Missing reference ranges: see `models.json::missing_reference_models` (no 1B–2B general-purpose model installed; restoration requires an explicit tag choice and network pull).",
            ""]
    out += ["## 2. Historical results (Rounds 2–6; NOT longitudinal-suite results)",
            "",
            "Rounds 2–6 used different problem sets, models, quantizations, and inference budgets. These numbers are historical records, never mixed into longitudinal comparisons. Unfavorable and inconclusive results are included in full.",
            ""]
    titles = {"round02": "Round 2 — blind 8-problem set (no seed pinning; num_predict 512; max repairs 2)",
              "round03": "Round 3 — THEOREMS_40, 3 arms (temp 0.1, seed 42, num_predict 384, max repairs 1)",
              "round04": "Round 4 — fresh held-out H01–H20, 7 arms (temp 0.1, seed 42, num_predict 320, max repairs 1)",
              "round05": "Round 5 — deterministic benchmark (zero LLM) + optional Arm F narrative baseline",
              "round06": "Round 6 — local-model self-hosting pilot, 10 problems (temp 0.1, seed 42, num_predict 384, max repairs 1)"}
    for rnd in sorted(recomputed):
        if rnd == "round07" or rnd not in titles:
            continue
        man = manifests.get(rnd, {})
        out += [f"### {titles[rnd]}", ""]
        if man.get("models"):
            out.append("Subject model(s): " + ", ".join(f"`{m['tag']}`" + ("" if m.get("installed", True) else " *(no longer installed)*") for m in man["models"]))
            out.append("")
        out += [fmt_arm_table(rnd, recomputed[rnd]), ""]
        chart = next((p for name, p in charts if name == rnd), None)
        if chart:
            rel = "../" + str(chart.relative_to(REPO))
            out += [f"![{rnd} verified]({rel})", ""]
    out += ["## 3. Within-round MORPH vs direct deltas (same model, same problem set)",
            "",
            longitudinal_delta_table(recomputed),
            "",
            "Deltas are computed from raw rows by the generator. Cross-round comparison is invalid where models/quantizations/sets differ (e.g. Round 6's `qwen4:35b-a3b-nvfp4` is uninstalled and BF16-vs-NVFP4 subjects differ from Round 7 plans).",
            ""]
    out += ["## 4. Frozen longitudinal suite v1 (Round 7 onward)",
            "",
            f"Suite `{suite['suite_id']} v{suite['version']}` frozen {suite['frozen_utc']}: {len(suite['problems'])} problems, arms A–F.",
            "",
            "| Arm | Status |", "|---|---|"]
    for arm, spec in suite["arms"].items():
        out.append(f"| {arm} | {spec['status']} |")
    r7 = recomputed.get("round07") or {}
    r7_runs = r7.get("runs") or {}
    if r7_runs:
        refs = sorted({
            "compiler `" + (r.get("compiler_commit") or "?")[:7] + "` / harness `"
            + (r.get("harness_commit") or "?")[:7] + "`"
            for r in r7_runs.values()
        })
        out += [
            "",
            "### Correction note (2026-12-09)",
            "",
            "- The originally published 95% confidence intervals displayed `[0–0]` for every nonempty group. Cause: a reporting-path defect — the canonical Wilson-interval import failed silently and the renderer fell back to zeros. The defect is fixed in `benchmarks/scripts/report_benchmarks.py`; a missing or invalid interval now aborts report generation instead of rendering a fabricated value. The frozen runner's own `summary.json` records always contained the correct intervals.",
            "- Raw benchmark observations, success counts, kernel receipts, and certification receipts are **unchanged**; no language model was rerun. This report recomputes every interval from the original raw records.",
            "- Single documented statistical definition: 95% Wilson score interval (`benchmarks/controlled_experiment.py::wilson_ci_95`, z = 1.959963984540054), reported as percentages rounded to one decimal place; point estimates are displayed at the same precision.",
            "- The complementarity analysis below (\"Complementary Proof Pathways and the Oracle Routing Ceiling\") is a **new descriptive analysis of existing results**; its union figure is a post-hoc oracle union, not a demonstrated adaptive-routing rate.",
            "- Frozen references are unchanged: " + "; ".join(refs) + ". No frozen prompt, raw record, compiler artifact, or harness behavior was modified.",
            "",
        ]
    if not r7_runs:
        out += ["",
                "**No suite-v1 model-inference run has been executed yet.** Round 7 results will appear here only after an actual run, with model digest and compiler commit SHA recorded per run. Arms D/F are pending the TeX proof frontend (Round 7 M5) and are reported as blockers, not passes.",
                ""]
    else:
        for rid, run in r7_runs.items():
            gate = run.get("gate") or {}
            gate_str = "**PASSED**" if gate.get("passed") else "**FAILED**"
            wall = run.get("wall_total_s")
            wall_str = f"{wall} s" if wall is not None else "n/r"
            out += ["",
                    f"### Run `{rid}` (stage: {run.get('stage')})",
                    "",
                    f"- Executed {run.get('utc')} · compiler `{(run.get('compiler_commit') or '?')[:7]}` · harness `{(run.get('harness_commit') or '?')[:7]}` · {run['n_cells']} cells · wall {wall_str}",
                    f"- Integrity gate: {gate_str}{'' if gate.get('derived_from_raw_rows') else ' (pilot gate.json)'} · api-error cells: {run['api_errors']} · statement-check disagreements: {run['disagreements']}",
                    "- Arms D/F remain pending implementation; they are recorded as blockers in the frozen suite, never as passes.",
                    "- Full provenance (model digests, controls, host): `runs/" + str(rid) + "/provenance.json`.",
                    "",
                    "| Model | Arm | Verified [95% CI] | Comparable-certified | Certified-stmt | First-pass | Tokens | Failure categories |",
                    "|---|---|---|---|---|---|---|---|"]
            for tag in ("llama3.1:8b", "qwen3.5:9b", "qwen3.5:4b"):
                m = run["models"].get(tag)
                if not m:
                    continue
                for arm in ("A_direct_lean", "B_assisted_lean", "C_morph_python", "E_morph_discourse"):
                    a = m["arms"].get(arm)
                    if not a or not a["n"]:
                        continue
                    vk, n = a["verified_k"], a["n"]
                    ci = a.get("verified_ci95")
                    if not _ci_valid(ci):
                        fail(
                            f"round07 {rid}: {tag}/{arm}: missing or invalid 95% Wilson CI "
                            f"for {vk}/{n}; refusing to render an interval (erratum 2026-12-09)"
                        )
                        continue
                    fails = ", ".join(
                        f"{k}×{v}" for k, v in sorted(a["failures"].items(), key=lambda kv: (-kv[1], kv[0]))[:3]
                    ) or "—"
                    out.append(
                        f"| `{tag}` | {arm} | {vk}/{n} ({100.0 * vk / n:.1f}% [{ci[0]:.1f}–{ci[1]:.1f}]) "
                        f"| {a['comparable_k']}/{n} | {a['certified_k']}/{n} | {a['first_pass_k']}/{n} "
                        f"| {a['total_tokens']} | {fails} |"
                    )
            sc = run.get("scaling") or {}
            order = [t for t in ("qwen3.5:4b", "llama3.1:8b", "qwen3.5:9b") if t in sc]
            if order:
                seg = []
                for t in order:
                    d = sc[t].get("C_minus_A")
                    seg.append(t + ": " + ("n/a" if d is None else f"{d:+g} pp"))
                out += ["",
                        "Scaling check (capacity order qwen3.5:4b < llama3.1:8b < qwen3.5:9b), C−A verified-rate delta: "
                        + "; ".join(seg) + ".",
                        "",
                        "The scaling hypothesis (MORPH benefit increases as capacity decreases) is **tested, not assumed**; "
                        "small-n run, no superiority claim.",
                        ""]
            chart = next((p for name, p in charts if name == f"round07:{rid}"), None)
            if chart:
                rel = "../" + str(chart.relative_to(REPO))
                out += [f"![{rid} verified by arm]({rel})", ""]
            if run.get("stage") == "full":
                out += complementarity_section(rid, run)
    out += longitudinal_rerun_section(recomputed, charts)
    out += ["## 6. Reproduction",
            "",
            "```",
            "python3 benchmarks/scripts/freeze_reference_suite.py     # regenerate frozen suite (byte-identical given same sources)",
            "python3 benchmarks/scripts/report_benchmarks.py          # regenerate this file, plots, README section",
            "python3 benchmarks/scripts/report_benchmarks.py --check  # validate + drift detection (exit 1 on inconsistency)",
            "```",
            "",
            "Raw records: `benchmarks/results/round*/manifest.json` index the canonical raw artifacts (Rounds 1–5 artifacts preserved verbatim at original paths).",
            ""]
    return "\n".join(out)


def generate_readme_section(recomputed: dict, manifests: dict, models: dict, suite: dict, charts: list[tuple[str, Path]]) -> str:
    lines = [BEGIN_MARKER,
             "## Small Language Models, Formal Mathematics",
             "",
             "*Generated section - regenerate with `python3 benchmarks/scripts/report_benchmarks.py`. Historical results are separated from longitudinal suite-v1 results below.*",
             "",
             "### Reference models (permanent, per policy)",
             "",
             "| Model | Size | Quantization | Status |",
             "|---|---|---|---|"]
    for m in models["models"]:
        if m["role"] in ("reference_small", "available_small"):
            params = m.get("parameters_total_b")
            pstr = f"{params}B" if params else "not measured"
            status = "installed" if m["installed"] else "**no longer installed**"
            lines.append(f"| `{m['tag']}` | {pstr} | {m.get('quantization')} | {status} |")
    lines += ["", "No 1B–2B general-purpose model is installed; restoration requires an explicit tag choice (see `docs/MODEL_PROVENANCE.md`). Large models (e.g. `qwen4:35b-a3b-mlx-bf16`, `gemma4:26b`) are supplementary only and never replace the reference suite.",
              "",
              "### Historical small-model results (Rounds 2–6; historical, not longitudinal)",
              ""]
    r2 = recomputed.get("round02")
    if r2:
        lines.append(f"- **Round 2 (llama3.1:8b, N=8, no seed)**: MORPH {r2['morph_verified_after_repair']}/{r2['morph_n']} verified after repair ({r2['morph_first_pass_verified']}/{r2['morph_n']} first pass); Direct Lean {r2['direct_verified']}/{r2['direct_n']}.")
    r3 = recomputed.get("round03")
    if r3:
        for tag in sorted(r3):
            a, b, c = r3[tag]["A_direct_lean"], r3[tag]["B_morph"], r3[tag]["C_assisted_lean"]
            lines.append(f"- **Round 3 ({tag}, N=40)**: Direct {a['verified']}/40; MORPH Python {b['verified']}/40 (first pass {b['first_pass']}); Assisted {c['verified']}/40.")
    r4 = recomputed.get("round04")
    if r4:
        for tag in sorted(r4):
            e = r4[tag]["E_morph_r4_discourse"]; a = r4[tag]["A_direct_lean"]; g = r4[tag]["G_morph_r4_uncertified"]
            lines.append(f"- **Round 4 ({tag}, N=20 fresh held-out)**: Direct {a['verified']}/20; MORPH Discourse {e['verified']}/20; uncertified diagnostic arm G {g['verified']}/20 with **{g['uncertified_slips']} statement slips** (certification necessity).")
    r5 = recomputed.get("round05")
    if r5:
        o, af = r5["overall"], r5["armF"]
        lines.append(f"- **Round 5 (deterministic, zero LLM)**: {o['clean_axioms']}/{o['total_declarations']} clean axioms; round-trip {o['roundtrip_verified']}/{o['roundtrip_attempted']}. Arm F narrative baseline ({af['model']}, N={af['n']}): **{af['certified']}/{af['n']} certified**.")
    r6 = recomputed.get("round06")
    if r6:
        a, b, c = r6["A_direct_lean"], r6["B_morph_python"], r6["C_morph_discourse"]
        lines.append(f"- **Round 6 (qwen4:35b-a3b-nvfp4 — no longer installed, N=10)**: Direct {a['verified']}/10; MORPH Python {b['verified']}/10 (certified {b['certified']}/6 verified); MORPH Discourse {c['verified']}/10 (first pass {c['first_pass']}); deterministic arms D {r6['D_reverse']['clean_axioms']}/{r6['D_reverse']['declarations']} clean, E {r6['E_roundtrip']['roundtrip_verified']}/{r6['E_roundtrip']['n']} round-trip.")
    lines += ["", "Cross-round numbers are **not** comparable: different problem sets, models, quantizations, and budgets (see `docs/BENCHMARK_HISTORY.md`). Arm G (Round 4) and Arm F (Round 5) record unfavorable/diagnostic results deliberately.",
              "",
              "### Frozen longitudinal suite v1 (Round 7+)",
              "",
              ""]
    r7 = recomputed.get("round07") or {}
    r7_runs = r7.get("runs") or {}
    if not r7_runs:
        lines += [f"`{suite['suite_id']} v{suite['version']}`: 40 problems, 6 arms (A direct, B assisted, C Python, D TeX, E discourse, F combined). Arms D/F pending the TeX proof frontend. **No suite-v1 run executed yet** — results will be generated here with model digest + compiler commit SHA per run.",
                  ""]
    for rid, run in r7_runs.items():
        gate = run.get("gate") or {}
        gate_str = "gate PASSED" if gate.get("passed") else "**gate FAILED**"
        if gate.get("derived_from_raw_rows"):
            gate_str += " (derived from raw rows)"
        seg = []
        for tag in ("llama3.1:8b", "qwen3.5:9b", "qwen3.5:4b"):
            m = run["models"].get(tag)
            if not m:
                continue
            parts = []
            for arm, label in (
                ("A_direct_lean", "A"), ("B_assisted_lean", "B"),
                ("C_morph_python", "C"), ("E_morph_discourse", "E"),
            ):
                a = m["arms"].get(arm)
                if a and a["n"]:
                    parts.append(f"{label} {a['verified_k']}/{a['n']}")
            if parts:
                seg.append(tag + ": " + ", ".join(parts))
        lines.append(
            f"- **{rid}** (stage {run.get('stage')}, {gate_str}, {run['n_cells']} cells, "
            f"compiler {(run.get('compiler_commit') or '?')[:7]}): " + " · ".join(seg)
        )
    if r7_runs:
        lines += ["",
                  "> **Correction (2026-12-09):** previously displayed `[0–0]` 95% confidence intervals were invalid — a reporting-path defect, now fixed. Raw observations and success counts are unchanged; intervals are recomputed from the original data, and a missing or invalid interval now aborts report generation. A new post-hoc complementarity analysis (oracle union — not a demonstrated routing rate) is included in `docs/SMALL_MODEL_RESULTS.md`."]
    r8 = recomputed.get(POST_MILESTONE_KEY) or {}
    r8_runs = r8.get("runs") or {}
    if r8_runs:
        r7r = (recomputed.get("round07") or {}).get("runs") or {}
        frozen = r7r.get("baseline_full")
        if frozen:
            lines += ["", "### Post-milestone longitudinal rerun (Round 8)", ""]
            for rid, run in r8_runs.items():
                seg = []
                for tag in ("llama3.1:8b", "qwen3.5:9b", "qwen3.5:4b"):
                    fm = (frozen.get("models") or {}).get(tag)
                    rm = run["models"].get(tag)
                    if not fm or not rm:
                        continue
                    parts = []
                    for arm, label in (
                        ("A_direct_lean", "A"), ("B_assisted_lean", "B"),
                        ("C_morph_python", "C"), ("E_morph_discourse", "E"),
                    ):
                        fa, ra = fm["arms"].get(arm), rm["arms"].get(arm)
                        if fa and ra and fa["n"] and ra["n"]:
                            parts.append(f"{label} {fa['verified_k']}-{ra['verified_k']}")
                    if parts:
                        seg.append(tag + ": " + ", ".join(parts))
                lines.append(
                    f"- **{rid}** (stage {run.get('stage')}, {run['n_cells']} cells, compiler "
                    f"`{(run.get('compiler_commit') or '?')[:7]}`; frozen-rerun kernel-verified per 40): "
                    + " - ".join(seg)
                )
            lines += ["",
                      "> Longitudinal comparison on the frozen development suite (not held-out). Arms D/F "
                      "remain pending; no placeholder numbers. Paired deltas, McNemar tests, and full "
                      "tables: [`docs/SMALL_MODEL_RESULTS.md`](docs/SMALL_MODEL_RESULTS.md) section 5."]

    lines += ["",
              "Charts, full tables, denominators, and reproduction commands: [`docs/SMALL_MODEL_RESULTS.md`](docs/SMALL_MODEL_RESULTS.md) (auto-generated). Methodology: [`benchmarks/protocol.md`](benchmarks/protocol.md). Provenance: [`docs/MODEL_PROVENANCE.md`](docs/MODEL_PROVENANCE.md). History: [`docs/BENCHMARK_HISTORY.md`](docs/BENCHMARK_HISTORY.md).",
              "",
              "```bash",
              "python3 benchmarks/scripts/report_benchmarks.py          # regenerate all numbers/charts",
              "python3 benchmarks/scripts/report_benchmarks.py --check  # drift detection",
              "```",
              END_MARKER]
    return "\n".join(lines)


def update_readme(section: str) -> None:
    text = README.read_text(encoding="utf-8")
    if BEGIN_MARKER in text and END_MARKER in text:
        pre, rest = text.split(BEGIN_MARKER, 1)
        _, post = rest.split(END_MARKER, 1)
        new = pre + section + post
    else:
        raise SystemExit(f"README markers missing in {README}; add the marker pair manually first")
    README.write_text(new, encoding="utf-8")
    ok("README benchmark section regenerated")


# ---------------------------------------------------------------- main

def main() -> int:
    check_only = "--check" in sys.argv
    recs = load_records()
    models, suite, manifests = recs["models"], recs["suite"], recs["manifests"]

    recomputed: dict[str, dict] = {}
    claim_results: list[tuple[bool, str]] = []
    for name, man in manifests.items():
        try:
            rec = recompute_round(name, man)
        except Exception as exc:
            fail(f"{name}: recompute crashed: {exc}")
            continue
        recomputed[name] = rec
        claim_results += check_claims(name, man, rec)

    passed = sum(1 for good, _ in claim_results if good)
    for good, label in claim_results:
        if not good:
            fail(label)
    ok(f"historical-document drift check: {passed}/{len(claim_results)} claims reproduced from raw rows")

    charts = charts_for_rounds(recomputed) if not check_only else []
    if not check_only:
        PLOTS.mkdir(parents=True, exist_ok=True)
        for _, p in charts:
            ok(f"chart -> {p.relative_to(REPO)}")
        smd = generate_small_model_results(recomputed, manifests, models, suite, charts)
        (DOCS / "SMALL_MODEL_RESULTS.md").write_text(smd, encoding="utf-8")
        ok("docs/SMALL_MODEL_RESULTS.md regenerated")
        update_readme(generate_readme_section(recomputed, manifests, models, suite, charts))

    if FAILURES:
        print(f"\n{len(FAILURES)} consistency/schema failures")
        return 1
    print("\nAll schema and consistency checks passed" + ("" if check_only else "; reports regenerated"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
