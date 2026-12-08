"""Round 8 focused verification: re-run all 10 Round 5 true-round-trip targets.

Purpose: confirm OB-R6-01 discharge (M1 arithmetic certificate reconstruction:
elem_01_sq_sum ring normal-form chain, elem_14_int_succ_lt linear difference
certificate) and check for regressions on the other 8 targets, against the
actual Lean 4 kernel.

Deterministic (zero LLM). Writes benchmarks/round8_roundtrip_results.json.
"""

from __future__ import annotations

import json
import re
import sys
import tempfile
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))

from src.morph.reverse.reverse_pipeline import MorphReverseCompiler  # noqa: E402

BENCH_SRC = (REPO_ROOT / "benchmarks" / "round5_benchmark.py").read_text(encoding="utf-8")


def _tier_source(var_name: str) -> str:
    m = re.search(rf'{var_name} = r"""(.*?)"""', BENCH_SRC, re.S)
    if m is None:
        raise RuntimeError(f"could not extract {var_name} from round5_benchmark.py")
    return m.group(1)


RT_TARGETS = {
    "lean-mathlib": [
        "elem_01_sq_sum",
        "elem_07_am_gm_2",
        "elem_11_rat_div_cancel",
        "elem_14_int_succ_lt",
        "elem_17_int_trans",
        "elem_27_pythag_345",
    ],
    "lean-core": [
        "struct_01_lemma_a",
        "struct_03_chain_3",
        "struct_08_eq_chain",
        "struct_18_comp_cert_large",
    ],
}

# M1 discharge targets: these must now carry a complete, justified derivation
# (statement-driven certificate reconstruction) with no unresolved obligations.
M1_DISCHARGED = {"elem_01_sq_sum", "elem_14_int_succ_lt"}


def main() -> int:
    tier_src = {
        "lean-mathlib": "import Mathlib.Tactic\n" + _tier_source("TIER_A_LEAN").lstrip("\n"),
        "lean-core": _tier_source("TIER_D_LEAN").lstrip("\n"),
    }
    rows: list[dict] = []
    with tempfile.TemporaryDirectory(prefix="morph_r8_rt_") as td:
        for profile, names in RT_TARGETS.items():
            src_path = Path(td) / f"tier_{profile}.lean"
            src_path.write_text(tier_src[profile], encoding="utf-8")
            rev = MorphReverseCompiler(REPO_ROOT, profile=profile)
            for name in names:
                t0 = time.perf_counter()
                res = rev.decompile_lean_file(
                    src_path, theorem_names=[name], level="exposition", roundtrip=True
                )[0]
                rows.append(
                    {
                        "tier": profile,
                        "name": name,
                        "extracted_ok": res.extracted.ok,
                        "clean_axioms": res.extracted.clean_axioms,
                        "highest_status": res.trust.highest_status().value,
                        "roundtrip_status": res.roundtrip_status,
                        "roundtrip_verified": res.trust.round_trip_verified,
                        "derivation_certified": res.trust.derivation_certified,
                        "justification_complete": res.discourse.justification_complete,
                        "discourse_notes": list(res.discourse.discourse_notes),
                        "unresolved_obligations": list(res.trust.unresolved_obligations),
                        "debruijn_hash": res.debruijn_hash,
                        "elapsed_s": round(time.perf_counter() - t0, 3),
                    }
                )
                print(
                    f"{name}: status={rows[-1]['highest_status']} "
                    f"roundtrip={res.roundtrip_status} "
                    f"justified={rows[-1]['justification_complete']}",
                    flush=True,
                )
    n_rt = sum(1 for r in rows if r["roundtrip_verified"])
    by_name = {r["name"]: r for r in rows}
    m1_ok = all(
        by_name[n]["justification_complete"]
        and not by_name[n]["unresolved_obligations"]
        and by_name[n]["roundtrip_verified"]
        for n in M1_DISCHARGED
    )
    summary = {
        "targets": len(rows),
        "roundtrip_verified": n_rt,
        "all_verified": n_rt == len(rows),
        "m1_discharged_targets": sorted(M1_DISCHARGED),
        "m1_discharge_ok": m1_ok,
        "rows": rows,
    }
    out = REPO_ROOT / "benchmarks" / "round8_roundtrip_results.json"
    out.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(
        f"SUMMARY: {n_rt}/{len(rows)} round-trip verified; "
        f"M1 discharge {'OK' if m1_ok else 'FAILED'} -> {out}"
    )
    return 0 if summary["all_verified"] and m1_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
