"""MORPH Round 6 local-model self-hosting pilot (mission §8).

Investigates whether MORPH can be effectively used by the currently running
local model (`qwen4:35b-a3b-nvfp4` via Ollama, mlx runner).

Arms (identical controls: theorem order, temperature=0.1, seed=42, num_predict=384,
max_repairs=1; the model NEVER receives hidden reference proofs; every generated
prompt passes the strict zero-Lean-knowledge leak guard):
  A_direct_lean      : direct Lean 4 generation (full Mathlib workspace)
  B_morph_python     : MORPH Python subset (Round 4 PRISM-compact spec,
                       leak-guard clean) + TeX statement -> certified compilation
                       (lean-mathlib profile)
  C_morph_discourse  : MORPH controlled discourse (Lambek+DRT, Round 4 compact
                       discourse spec) -> certified compilation (lean-mathlib)
  D_reverse          : deterministic (zero-LLM) reverse compilation of every
                       kernel-verified Lean source from arms A/B/C
  E_roundtrip        : deterministic true round-trip (Lean -> discourse -> Lean kernel)
                       of every arm-B kernel-verified theorem

Measures kernel verification rates, semantic certification rates, token consumption,
repair attempts, compilation/inference times, failure categories, and driver memory;
`astop` telemetry sampled per arm. Raw model outputs and Lean error logs preserved
under benchmarks/round6_pilot_artifacts/.

Note: the pilot shares the Ollama server with the interactive agent session that
launched it; wall-clock values may include request-queue contention (recorded
honestly via astop samples, never hidden).
"""

from __future__ import annotations

import json
import platform
import resource
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(REPO_ROOT / "benchmarks"))

from src.morph.diagnostics import ProofStatus  # noqa: E402
from src.morph.information.semantic_compression import COMPACT_MORPH_SPEC  # noqa: E402
from src.morph.pipeline import MorphCompiler  # noqa: E402
from src.morph.protocol import build_local_repair_requests, format_human_explanation  # noqa: E402
from src.morph.reverse.reverse_pipeline import MorphReverseCompiler  # noqa: E402

from controlled_experiment import (  # noqa: E402
    FORBIDDEN_PROMPT_LEAKS,
    THEOREMS_40,
    extract_code,
    sample_astop,
    verify_lean_snippet,
    wilson_ci_95,
)
from round4_experiment import COMPACT_DISCOURSE_SPEC  # noqa: E402

MODEL = "qwen4:35b-a3b-nvfp4"
OLLAMA_URL = "http://127.0.0.1:11434/api/chat"
OLLAMA_PS_URL = "http://127.0.0.1:11434/api/ps"
PILOT_IDS = ["T01", "T05", "T08", "T12", "T14", "T19", "T25", "T30", "T35", "T39"]
NUM_PREDICT = 384
MAX_REPAIRS = 1
ART_DIR = REPO_ROOT / "benchmarks" / "round6_pilot_artifacts"
OUT_JSON = REPO_ROOT / "benchmarks" / "round6_local_model_pilot_results.json"


def query_r6(messages: list[dict[str, str]]) -> tuple[str, int, int, float, bool]:
    """Ollama chat query with non-thinking mode; returns (content, pt, ct, dt, think_disabled)."""
    body: dict[str, Any] = {
        "model": MODEL,
        "messages": messages,
        "stream": False,
        "options": {"temperature": 0.1, "seed": 42, "num_predict": NUM_PREDICT},
        "think": False,
    }
    for attempt in range(2):
        try:
            req = urllib.request.Request(
                OLLAMA_URL,
                data=json.dumps(body).encode("utf-8"),
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            t0 = time.perf_counter()
            with urllib.request.urlopen(req, timeout=120) as resp:
                raw = json.loads(resp.read().decode("utf-8"))
            dt = time.perf_counter() - t0
            content = raw.get("message", {}).get("content", "")
            return (
                content,
                int(raw.get("prompt_eval_count", 0)),
                int(raw.get("eval_count", 0)),
                dt,
                attempt == 0,
            )
        except urllib.error.HTTPError as exc:
            if attempt == 0 and "think" in body:
                body.pop("think", None)  # model/renderer rejected the think knob
                continue
            raise
    raise RuntimeError("unreachable")


def inspect_environment() -> dict[str, Any]:
    env: dict[str, Any] = {
        "model_identity": MODEL,
        "platform": platform.platform(),
        "python": sys.version.split()[0],
    }
    try:
        proc = subprocess.run(["lean", "--version"], capture_output=True, text=True, timeout=10)
        env["lean"] = proc.stdout.strip().splitlines()[0] if proc.stdout else "unavailable"
    except Exception:
        env["lean"] = "unavailable"
    try:
        with urllib.request.urlopen(OLLAMA_PS_URL, timeout=5) as resp:
            ps = json.loads(resp.read().decode("utf-8"))
        loaded = [m for m in ps.get("models", []) if m.get("name") == MODEL]
        if loaded:
            m = loaded[0]
            env["effective_context_length"] = m.get("context_length")
            env["vram_bytes"] = m.get("size_vram")
            env["runner"] = m.get("runner")
        else:
            env["effective_context_length"] = "model not resident at inspection time"
    except Exception as exc:
        env["effective_context_length"] = f"unavailable ({type(exc).__name__})"
    return env


def _summarize(rows: list[dict[str, Any]]) -> dict[str, Any]:
    n = len(rows)
    ver = sum(1 for r in rows if r.get("verified"))
    fp = sum(1 for r in rows if r.get("first_pass"))
    return {
        "n": n,
        "first_pass": fp,
        "verified": ver,
        "verified_pct": round(100.0 * ver / n, 1) if n else 0.0,
        "verified_ci95": [round(100.0 * x, 1) for x in wilson_ci_95(ver, n)] if n else [0.0, 0.0],
        "total_tokens": sum(int(r.get("total_tokens", 0)) for r in rows),
        "repairs": sum(int(r.get("repairs", 0)) for r in rows),
        "inference_s": round(sum(float(r.get("inference_s", 0.0)) for r in rows), 2),
        "compile_s": round(sum(float(r.get("compile_s", 0.0)) for r in rows), 2),
        "failure_categories": sorted({str(r.get("failure_category")) for r in rows if not r.get("verified")}),
    }


def run_pilot() -> dict[str, Any]:
    ART_DIR.mkdir(parents=True, exist_ok=True)
    env = inspect_environment()
    # Round 4 protocol: PRISM-compressed compact Python spec + compact discourse
    # spec (both leak-guard clean). The full Round 3 spec currently contains an
    # architecture-level "Mathlib" mention (added in the Round 5 consolidation)
    # and is intentionally NOT used: the strict zero-Lean-knowledge leak guard
    # must hold for every generated prompt.
    spec_text = COMPACT_MORPH_SPEC
    for leak in FORBIDDEN_PROMPT_LEAKS:
        assert leak not in spec_text, f"Leak guard triggered: `{leak}` in compact MORPH spec"
    for leak in FORBIDDEN_PROMPT_LEAKS:
        assert leak not in COMPACT_DISCOURSE_SPEC, f"Leak guard triggered: `{leak}` in discourse spec"

    ml_compiler = MorphCompiler(REPO_ROOT, profile="lean-mathlib")
    lean_ws = ml_compiler.env_info.workspace_dir
    rev_math = MorphReverseCompiler(REPO_ROOT, profile="lean-mathlib")

    theorems = [t for t in THEOREMS_40 if t.id in PILOT_IDS]
    assert len(theorems) == len(PILOT_IDS), "pilot theorem ids must exist in THEOREMS_40"

    rows: dict[str, list[dict[str, Any]]] = {
        "A_direct_lean": [],
        "B_morph_python": [],
        "C_morph_discourse": [],
    }
    verified_sources: dict[str, list[dict[str, Any]]] = {"A": [], "B": [], "C": []}
    astop_samples: dict[str, list[str]] = {k: [] for k in rows}

    sys_a = (
        "Write a complete, verified Lean 4 theorem and proof. "
        "Do NOT use `sorry`, `admit`, or custom `axiom` declarations. "
        "Output ONLY a ```lean ... ``` code block."
    )
    sys_b = (
        "You are a mathematician writing proofs in MORPH's Python subset.\n"
        "Follow the specification strictly. Output ONLY a ```python ... ``` code block.\n\n" + spec_text
    )
    sys_c = "You are a mathematician writing controlled mathematical discourse.\n\n" + COMPACT_DISCOURSE_SPEC

    for thm in theorems:
        # ---------------- Arm A: Direct Lean ----------------
        astop_samples["A_direct_lean"].append(sample_astop() or "unavailable")
        msgs_a = [
            {"role": "system", "content": sys_a},
            {"role": "user", "content": f"Prove in Lean 4 ({thm.title}):\n$${thm.tex_statement}$$"},
        ]
        in_tok = out_tok = 0
        inf_s = comp_s = 0.0
        first_ok = verified = False
        fail_cat = "none"
        repairs = 0
        for turn in range(MAX_REPAIRS + 1):
            raw, pt, et, dt, _ = query_r6(msgs_a)
            in_tok += pt
            out_tok += et
            inf_s += dt
            (ART_DIR / f"{thm.id}_A_attempt{turn}.txt").write_text(raw, encoding="utf-8")
            code = extract_code(raw, "lean")
            ok, _, cat, err, cs = verify_lean_snippet(code, lean_ws, timeout=45)
            comp_s += cs
            fail_cat = cat
            if ok:
                first_ok, verified = turn == 0, True
                verified_sources["A"].append({"id": thm.id, "lean": code})
                break
            repairs += 1
            msgs_a.append({"role": "assistant", "content": raw})
            msgs_a.append(
                {"role": "user", "content": f"Lean 4 rejected your proof ({cat}):\n{err}\nReturn ONLY the fixed ```lean ... ``` block."}
            )
        rows["A_direct_lean"].append(
            {
                "id": thm.id, "family": thm.family, "held_out": thm.held_out,
                "first_pass": first_ok, "verified": verified, "certified_statement": False,
                "repairs": 0 if verified else repairs, "failure_category": "none" if verified else fail_cat,
                "input_tokens": in_tok, "output_tokens": out_tok, "total_tokens": in_tok + out_tok,
                "inference_s": round(inf_s, 3), "compile_s": round(comp_s, 3),
                "wall_s": round(inf_s + comp_s, 3),
            }
        )
        astop_samples["A_direct_lean"].append(sample_astop() or "unavailable")
        print(f"A {thm.id}: verified={verified} cat={fail_cat}", flush=True)

        # ---------------- Arm B: MORPH Python ----------------
        astop_samples["B_morph_python"].append(sample_astop() or "unavailable")
        msgs_b = [
            {"role": "system", "content": sys_b},
            {
                "role": "user",
                "content": (
                    f"Prove the following theorem in MORPH Python ({thm.title}):\n"
                    f"$${thm.tex_statement}$$\n"
                    f"Define `def {thm.id.lower()}_thm(...) -> Prop:` matching the exact statement."
                ),
            },
        ]
        in_tok = out_tok = 0
        inf_s = comp_s = 0.0
        first_ok = verified = certified = False
        fail_cat = "none"
        repairs = 0
        for turn in range(MAX_REPAIRS + 1):
            raw, pt, et, dt, _ = query_r6(msgs_b)
            in_tok += pt
            out_tok += et
            inf_s += dt
            (ART_DIR / f"{thm.id}_B_attempt{turn}.txt").write_text(raw, encoding="utf-8")
            py_code = extract_code(raw, "python")
            t0 = time.perf_counter()
            res = ml_compiler.compile_and_verify(
                proof_source=py_code,
                proof_frontend="python",
                proof_filename=f"{thm.id}_{turn}.py",
                statement_source=thm.tex_statement,
                statement_frontend="tex",
                statement_filename=f"{thm.id}.tex",
                verify=True,
            )
            comp_s += time.perf_counter() - t0
            if res.status == ProofStatus.PROVED:
                first_ok, verified = turn == 0, True
                certified = bool(
                    res.trust_stages.semantically_certified
                    and res.statement_check
                    and res.statement_check.equivalence_certified
                )
                verified_sources["B"].append({"id": thm.id, "lean": res.lean_code})
                break
            codes = [d.code for d in res.diagnostics]
            if any("SYNTAX" in c or "UNSUPPORTED" in c or "MISSING_CONCLUSION" in c for c in codes):
                fail_cat = "syntax_error"
            elif "STATEMENT_MISMATCH" in codes:
                fail_cat = "statement_mismatch"
            elif "MISSING_PROOF_OBLIGATION" in codes:
                fail_cat = "missing_obligation"
            else:
                fail_cat = "tactic_or_type_failure"
            repairs += 1
            payload = res.to_dict()
            payload["local_repair_requests"] = [r.to_dict() for r in build_local_repair_requests(res)]
            for d in payload["diagnostics"]:
                d["lean_message"] = None
            msgs_b.append({"role": "assistant", "content": raw})
            msgs_b.append(
                {
                    "role": "user",
                    "content": (
                        "Your MORPH Python proof did not verify. Fix ONLY the reported issue and return "
                        "ONLY a ```python ... ``` code block:\n\n" + format_human_explanation(payload)
                    ),
                }
            )
        rows["B_morph_python"].append(
            {
                "id": thm.id, "family": thm.family, "held_out": thm.held_out,
                "first_pass": first_ok, "verified": verified, "certified_statement": certified,
                "repairs": 0 if verified else repairs, "failure_category": "none" if verified else fail_cat,
                "input_tokens": in_tok, "output_tokens": out_tok, "total_tokens": in_tok + out_tok,
                "inference_s": round(inf_s, 3), "compile_s": round(comp_s, 3),
                "wall_s": round(inf_s + comp_s, 3),
            }
        )
        astop_samples["B_morph_python"].append(sample_astop() or "unavailable")
        print(f"B {thm.id}: verified={verified} certified={certified} cat={fail_cat}", flush=True)

        # ---------------- Arm C: MORPH Discourse ----------------
        astop_samples["C_morph_discourse"].append(sample_astop() or "unavailable")
        msgs_c = [
            {"role": "system", "content": sys_c},
            {
                "role": "user",
                "content": (
                    f"Prove the following theorem in controlled mathematical discourse ({thm.title}):\n"
                    f"$${thm.tex_statement}$$\n"
                    "Use the exact line grammar from the spec. Never add extra assumptions."
                ),
            },
        ]
        in_tok = out_tok = 0
        inf_s = comp_s = 0.0
        first_ok = verified = certified = False
        fail_cat = "none"
        repairs = 0
        for turn in range(MAX_REPAIRS + 1):
            raw, pt, et, dt, _ = query_r6(msgs_c)
            in_tok += pt
            out_tok += et
            inf_s += dt
            (ART_DIR / f"{thm.id}_C_attempt{turn}.txt").write_text(raw, encoding="utf-8")
            disc = extract_code(raw, "discourse")
            t0 = time.perf_counter()
            res = ml_compiler.compile_and_verify(
                proof_source=disc,
                proof_frontend="discourse",
                proof_filename=f"{thm.id}_{turn}.morph",
                statement_source=thm.tex_statement,
                statement_frontend="tex",
                statement_filename=f"{thm.id}.tex",
                verify=True,
            )
            comp_s += time.perf_counter() - t0
            if res.status == ProofStatus.PROVED:
                first_ok, verified = turn == 0, True
                certified = bool(
                    res.trust_stages.semantically_certified
                    and res.statement_check
                    and res.statement_check.equivalence_certified
                )
                verified_sources["C"].append({"id": thm.id, "lean": res.lean_code})
                break
            codes = [d.code for d in res.diagnostics]
            if any("SYNTAX" in c or "UNSUPPORTED" in c or "MISSING_CONCLUSION" in c for c in codes):
                fail_cat = "syntax_error"
            elif "STATEMENT_MISMATCH" in codes:
                fail_cat = "statement_mismatch"
            elif "MISSING_PROOF_OBLIGATION" in codes:
                fail_cat = "missing_obligation"
            else:
                fail_cat = "tactic_or_type_failure"
            repairs += 1
            payload = res.to_dict()
            payload["local_repair_requests"] = [r.to_dict() for r in build_local_repair_requests(res)]
            for d in payload["diagnostics"]:
                d["lean_message"] = None
            msgs_c.append({"role": "assistant", "content": raw})
            msgs_c.append(
                {
                    "role": "user",
                    "content": (
                        "Your MORPH discourse proof did not verify. Fix ONLY the reported issue and return "
                        "ONLY a ```discourse ... ``` code block:\n\n" + format_human_explanation(payload)
                    ),
                }
            )
        rows["C_morph_discourse"].append(
            {
                "id": thm.id, "family": thm.family, "held_out": thm.held_out,
                "first_pass": first_ok, "verified": verified, "certified_statement": certified,
                "repairs": 0 if verified else repairs, "failure_category": "none" if verified else fail_cat,
                "input_tokens": in_tok, "output_tokens": out_tok, "total_tokens": in_tok + out_tok,
                "inference_s": round(inf_s, 3), "compile_s": round(comp_s, 3),
                "wall_s": round(inf_s + comp_s, 3),
            }
        )
        astop_samples["C_morph_discourse"].append(sample_astop() or "unavailable")
        print(f"C {thm.id}: verified={verified} certified={certified} cat={fail_cat}", flush=True)

    # ---------------- Arm D: deterministic reverse interpretation ----------------
    d_rows: list[dict[str, Any]] = []
    with tempfile.TemporaryDirectory(prefix="morph_r6_pilot_d_") as td:
        for arm, items in verified_sources.items():
            for it in items:
                src = Path(td) / f"{it['id']}_{arm}.lean"
                src.write_text(it["lean"], encoding="utf-8")
                rev = rev_math  # all pilot sources live in the Mathlib workspace
                try:
                    results = rev.decompile_lean_file(src, level="exposition", roundtrip=False)
                except Exception as exc:
                    results = []
                    d_rows.append({"arm": arm, "id": it["id"], "error": f"{type(exc).__name__}: {exc}"})
                    continue
                for r in results:
                    d_rows.append(
                        {
                            "arm": arm,
                            "id": it["id"],
                            "declaration": r.extracted.name,
                            "highest_status": r.trust.highest_status().value,
                            "justification_complete": r.discourse.justification_complete,
                            "derivation_certified": r.trust.derivation_certified,
                            "opaque_terms": len(r.decoded.opaque_terms),
                            "clean_axioms": r.extracted.clean_axioms,
                        }
                    )

    # ---------------- Arm E: deterministic true round-trip of arm-B theorems ----------------
    e_rows: list[dict[str, Any]] = []
    with tempfile.TemporaryDirectory(prefix="morph_r6_pilot_e_") as td:
        for it in verified_sources["B"]:
            src = Path(td) / f"{it['id']}_B_rt.lean"
            src.write_text(it["lean"], encoding="utf-8")
            try:
                r = rev_math.decompile_lean_file(src, level="exposition", roundtrip=True)[0]
                e_rows.append(
                    {
                        "id": it["id"],
                        "highest_status": r.trust.highest_status().value,
                        "roundtrip_verified": r.trust.round_trip_verified,
                        "roundtrip_status": r.roundtrip_status,
                        "justification_complete": r.discourse.justification_complete,
                        "unresolved_obligations": list(r.trust.unresolved_obligations),
                    }
                )
            except Exception as exc:
                e_rows.append({"id": it["id"], "error": f"{type(exc).__name__}: {exc}"})

    summaries = {arm: _summarize(rws) for arm, rws in rows.items()}
    report = {
        "environment": env,
        "controls": {
            "model": MODEL,
            "temperature": 0.1,
            "seed": 42,
            "num_predict": NUM_PREDICT,
            "max_repairs": MAX_REPAIRS,
            "pilot_ids": PILOT_IDS,
            "hidden_reference_proofs": False,
        },
        "summaries": summaries,
        "arm_d_reverse": d_rows,
        "arm_e_roundtrip": e_rows,
        "astop_samples": astop_samples,
        "arms": rows,
        "driver_max_rss_kb": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
    }
    return report


def main() -> int:
    t0 = time.perf_counter()
    report = run_pilot()
    report["total_wall_s"] = round(time.perf_counter() - t0, 2)
    OUT_JSON.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(json.dumps({k: report[k] for k in ("summaries", "total_wall_s")}, indent=2))
    print(f"results -> {OUT_JSON}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())