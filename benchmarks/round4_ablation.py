"""Round 4 Deterministic Causal Ablation Suite.

Isolates the exact, deterministic impact of each Round 4 compiler subsystem:
1. Proof DAG Sharing ON vs OFF (node reduction, IR/Lean bytes, kernel verification)
2. Context-Pressure-Aware Scheduling ON vs OFF (peakLiveContext, avgLiveContext, admissibility, kernel verification)
3. Lambek + DRT Discourse Engine vs Legacy Round 1 Discourse (anaphora resolution, ambiguity rejection,
   discharged-hypothesis rejection, natural-language binder parsing, kernel verification)
4. Attribute Constraints ON vs OFF (partial division nonzero obligations, operator domain errors)
5. Compact Canonical Spec vs Round 3 Full Spec (prompt token compression & amortized MDL crossover N*)

Saves complete measurements to `benchmarks/round4_ablation_results.json`.
"""

from __future__ import annotations

import json
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from src.morph.diagnostics import ProofStatus
from src.morph.information.semantic_compression import COMPACT_MORPH_SPEC, estimate_tokens
from src.morph.pipeline import MorphCompiler


def sample_astop() -> str | None:
    try:
        proc = subprocess.run(
            ["/usr/local/bin/astop", "agent-summary"],
            capture_output=True,
            text=True,
            timeout=5,
            check=False,
        )
        return proc.stdout.strip() if proc.returncode == 0 else None
    except Exception:
        return None


DAG_AND_SCHEDULING_CORPUS: list[tuple[str, str]] = [
    (
        "dag_dup_3x",
        """
def dag_dup_3x(a: Int, b: Int) -> Prop:
    ha = assume(a >= 0)
    hb = assume(b >= 0)
    s1 = have(a + b >= 0, using=[ha, hb])
    s2 = have(a + b >= 0, using=[ha, hb])
    s3 = have(a + b >= 0, using=[ha, hb])
    final = have(a + b + a + b >= 0, using=[s2, s3])
    return final
""",
    ),
    (
        "dag_dup_chain_4x",
        """
def dag_dup_chain_4x(x: Int, y: Int, z: Int) -> Prop:
    hx = assume(x >= 1)
    hy = assume(y >= 1)
    hz = assume(z >= 1)
    a1 = have(x + y >= 2, using=[hx, hy])
    a2 = have(x + y >= 2, using=[hx, hy])
    b1 = have(y + z >= 2, using=[hy, hz])
    b2 = have(y + z >= 2, using=[hy, hz])
    final = have(x + 2 * y + z >= 4, using=[a2, b2])
    return final
""",
    ),
    (
        "sched_interleaved_2chains",
        """
def sched_interleaved_2chains(x: Int, y: Int) -> Prop:
    hx = assume(x >= 1)
    hy = assume(y >= 1)
    a1 = have(x + 1 >= 2, using=[hx])
    b1 = have(y + 1 >= 2, using=[hy])
    a2 = have(x + 2 >= 3, using=[a1])
    b2 = have(y + 2 >= 3, using=[b1])
    final = have(x + y >= 2, using=[a2, b2])
    return final
""",
    ),
    (
        "sched_interleaved_3chains",
        """
def sched_interleaved_3chains(x: Int, y: Int, z: Int) -> Prop:
    hx = assume(x >= 1)
    hy = assume(y >= 1)
    hz = assume(z >= 1)
    a1 = have(x + 1 >= 2, using=[hx])
    b1 = have(y + 1 >= 2, using=[hy])
    c1 = have(z + 1 >= 2, using=[hz])
    a2 = have(x + 2 >= 3, using=[a1])
    b2 = have(y + 2 >= 3, using=[b1])
    c2 = have(z + 2 >= 3, using=[c1])
    final = have(x + y + z >= 3, using=[a2, b2, c2])
    return final
""",
    ),
]


DISCOURSE_ABLATION_CORPUS: list[tuple[str, str, str]] = [
    (
        "anaphora_inequality",
        "positive_proved",
        """
Theorem anaphora_inequality:
Let a, b, c be integers.
Assume h1: a <= b.
Assume h2: b <= c.
Goal: a <= c + 1.
By the preceding inequality, s1: b <= c + 1.
Since h1, s1, s2: a <= c + 1.
QED.
""",
    ),
    (
        "anaphora_assumption",
        "positive_proved",
        """
Theorem anaphora_assumption:
Let x, y be integers.
Assume h1: x >= 2.
Goal: x + 1 >= 3.
By the previous assumption, s1: x + 1 >= 3.
QED.
""",
    ),
    (
        "complementary_case",
        "positive_proved",
        """
Theorem complementary_case:
Let x be an integer.
Goal: x >= 0 or -x > 0.
Consider two cases: x >= 0.
Case 1 (h_pos):
Since h_pos, p1: x >= 0 or -x > 0.
In the second case (h_neg):
Since h_neg, p2: x >= 0 or -x > 0.
QED.
""",
    ),
    (
        "natural_let_and_same_arg",
        "positive_proved",
        """
Theorem natural_let_and_same_arg:
Let x be an arbitrary integer.
Assume h1: x >= 1.
Goal: x + 2 >= 3.
Since h1, s1: x + 1 >= 2.
By the same argument, s2: x + 2 >= 3.
QED.
""",
    ),
    (
        "ambiguous_quantifier_scope",
        "negative_must_reject",
        """
Theorem amb_scope:
Let x, y in Real.
For every x in Real, x < y for some y in Real.
Goal: x <= y.
QED.
""",
    ),
    (
        "discharged_branch_hyp",
        "negative_must_reject",
        """
Theorem discharged_hyp:
Let x be an integer.
Goal: x >= 0.
Consider two cases: x >= 0.
Case 1 (h_pos): x >= 0.
In the second case (h_neg):
Since h_pos, h_bad: x >= 0.
QED.
""",
    ),
]


ATTRIBUTE_ABLATION_CORPUS: list[tuple[str, str, str]] = [
    (
        "unchecked_partial_div",
        "expect_obligation",
        """
def unchecked_partial_div(x: Rat, y: Rat) -> Prop:
    s1 = have(x / y == x / y)
    return s1
""",
    ),
    (
        "guarded_partial_div",
        "expect_clean",
        """
def guarded_partial_div(x: Rat, y: Rat) -> Prop:
    hy = assume(y != 0)
    s1 = have(x / y == x / y, using=[hy])
    return s1
""",
    ),
    (
        "operator_domain_det_scalar",
        "expect_error",
        """
def operator_domain_det_scalar(x: Int) -> Prop:
    s1 = have(det(x) == 0)
    return s1
""",
    ),
]


def run_ablations() -> dict[str, Any]:
    t_start = time.perf_counter()
    astop_before = sample_astop()

    c_full = MorphCompiler(REPO_ROOT, profile="lean-core")
    c_no_sharing = MorphCompiler(REPO_ROOT, profile="lean-core", enable_proof_sharing=False)
    c_no_sched = MorphCompiler(REPO_ROOT, profile="lean-core", enable_context_scheduling=False)
    c_no_opt = MorphCompiler(
        REPO_ROOT,
        profile="lean-core",
        enable_proof_sharing=False,
        enable_context_scheduling=False,
    )
    c_legacy_disc = MorphCompiler(REPO_ROOT, profile="lean-core", enable_lambek_discourse=False)
    c_no_attr = MorphCompiler(REPO_ROOT, profile="lean-core", enable_attribute_constraints=False)

    # 1. DAG Sharing & Context Scheduling Ablation
    dag_sched_rows: list[dict[str, Any]] = []
    for name, src in DAG_AND_SCHEDULING_CORPUS:
        r_full = c_full.compile_and_verify(src, proof_frontend="python", verify=True)
        r_no_share = c_no_sharing.compile_and_verify(src, proof_frontend="python", verify=True)
        r_no_sched = c_no_sched.compile_and_verify(src, proof_frontend="python", verify=True)
        r_no_opt = c_no_opt.compile_and_verify(src, proof_frontend="python", verify=True)

        dag_sched_rows.append(
            {
                "name": name,
                "full_proved": r_full.status == ProofStatus.PROVED,
                "no_opt_proved": r_no_opt.status == ProofStatus.PROVED,
                "nodes_no_opt": r_no_opt.complexity_profile.total_ir_nodes if r_no_opt.complexity_profile else None,
                "nodes_full": r_full.complexity_profile.total_ir_nodes if r_full.complexity_profile else None,
                "duplicates_removed": r_full.dag_compression.duplicates_removed if r_full.dag_compression else 0,
                "ir_bytes_no_share": r_no_share.complexity_profile.ir_bytes if r_no_share.complexity_profile else None,
                "ir_bytes_full": r_full.complexity_profile.ir_bytes if r_full.complexity_profile else None,
                "peak_live_before": r_full.context_scheduling.peak_live_before if r_full.context_scheduling else None,
                "peak_live_after": r_full.context_scheduling.peak_live_after if r_full.context_scheduling else None,
                "avg_live_before": r_full.context_scheduling.avg_live_before if r_full.context_scheduling else None,
                "avg_live_after": r_full.context_scheduling.avg_live_after if r_full.context_scheduling else None,
                "peak_live_no_sched": r_no_sched.complexity_profile.peak_live_context if r_no_sched.complexity_profile else None,
                "admissibility_preserved": r_full.context_scheduling.admissibility_preserved if r_full.context_scheduling else None,
            }
        )

    # 2. Lambek + DRT Discourse vs Legacy Discourse Ablation
    disc_rows: list[dict[str, Any]] = []
    for name, expected, src in DISCOURSE_ABLATION_CORPUS:
        verify_flag = expected == "positive_proved"
        r_r4 = c_full.compile_and_verify(src, proof_frontend="discourse", verify=verify_flag)
        r_leg = c_legacy_disc.compile_and_verify(src, proof_frontend="discourse", verify=verify_flag)
        r4_codes = [d.code for d in r_r4.diagnostics]
        leg_codes = [d.code for d in r_leg.diagnostics]
        if expected == "positive_proved":
            r4_pass = r_r4.status == ProofStatus.PROVED
            leg_pass = r_leg.status == ProofStatus.PROVED
        else:
            r4_pass = r_r4.status != ProofStatus.PROVED and (
                "QUANTIFIER_SCOPE_AMBIGUITY" in r4_codes or "DISCHARGED_HYPOTHESIS_REFERENCE" in r4_codes
            )
            leg_pass = r_leg.status != ProofStatus.PROVED and (
                "QUANTIFIER_SCOPE_AMBIGUITY" in leg_codes or "DISCHARGED_HYPOTHESIS_REFERENCE" in leg_codes
            )
        disc_rows.append(
            {
                "name": name,
                "expected": expected,
                "r4_lambek_drt_pass": r4_pass,
                "r4_status": r_r4.status.value,
                "r4_diag_codes": r4_codes,
                "r4_anaphora_resolved": (
                    sum(1 for a in r_r4.discourse_report.anaphora if a.success)
                    if r_r4.discourse_report
                    else 0
                ),
                "legacy_discourse_pass": leg_pass,
                "legacy_status": r_leg.status.value,
                "legacy_diag_codes": leg_codes,
            }
        )

    # 3. Attribute Constraints Ablation
    attr_rows: list[dict[str, Any]] = []
    for name, expected, src in ATTRIBUTE_ABLATION_CORPUS:
        r_on = c_full.compile_and_verify(src, proof_frontend="python", verify=False)
        r_off = c_no_attr.compile_and_verify(src, proof_frontend="python", verify=False)
        on_codes = [d.code for d in r_on.diagnostics]
        off_codes = [d.code for d in r_off.diagnostics]
        attr_rows.append(
            {
                "name": name,
                "expected": expected,
                "attr_on_obligations": len(r_on.attribute_eval.obligations) if r_on.attribute_eval else 0,
                "attr_on_codes": on_codes,
                "attr_off_codes": off_codes,
                "detected_by_attr_on": (
                    ("DIVISION_NONZERO_OBLIGATION" in on_codes)
                    if expected == "expect_obligation"
                    else (("OPERATOR_DOMAIN_MISMATCH" in on_codes or "TYPE_MISMATCH" in on_codes) if expected == "expect_error" else ("DIVISION_NONZERO_OBLIGATION" not in on_codes))
                ),
                "detected_by_attr_off": (
                    ("DIVISION_NONZERO_OBLIGATION" in off_codes)
                    if expected == "expect_obligation"
                    else (("OPERATOR_DOMAIN_MISMATCH" in off_codes or "TYPE_MISMATCH" in off_codes) if expected == "expect_error" else True)
                ),
            }
        )

    # 4. Prompt / Spec Compression (MDL) Analysis
    full_spec_txt = (REPO_ROOT / "docs" / "MORPH_SOURCE_SPEC.md").read_text(encoding="utf-8")
    full_spec_toks = estimate_tokens(full_spec_txt)
    compact_spec_toks = estimate_tokens(COMPACT_MORPH_SPEC)
    mdl_spec = {
        "full_spec_bytes": len(full_spec_txt.encode("utf-8")),
        "compact_spec_bytes": len(COMPACT_MORPH_SPEC.encode("utf-8")),
        "full_spec_est_tokens": full_spec_toks,
        "compact_spec_est_tokens": compact_spec_toks,
        "compression_ratio_pct": round(100.0 * (1.0 - compact_spec_toks / full_spec_toks), 2),
    }

    astop_after = sample_astop()
    report = {
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "wall_time_s": round(time.perf_counter() - t_start, 3),
        "astop_before": astop_before,
        "astop_after": astop_after,
        "dag_and_scheduling": dag_sched_rows,
        "discourse_lambek_drt_vs_legacy": disc_rows,
        "attribute_constraints": attr_rows,
        "spec_compression_mdl": mdl_spec,
        "summary": {
            "dag_total_duplicates_removed": sum(r["duplicates_removed"] for r in dag_sched_rows),
            "sched_cases_peak_reduced": sum(
                1 for r in dag_sched_rows
                if r["peak_live_before"] is not None and r["peak_live_after"] is not None
                and (r["peak_live_after"], r["avg_live_after"]) < (r["peak_live_before"], r["avg_live_before"])
            ),
            "discourse_r4_passed": sum(1 for r in disc_rows if r["r4_lambek_drt_pass"]),
            "discourse_legacy_passed": sum(1 for r in disc_rows if r["legacy_discourse_pass"]),
            "discourse_total": len(disc_rows),
            "attr_on_correct": sum(1 for r in attr_rows if r["detected_by_attr_on"]),
            "attr_off_correct": sum(1 for r in attr_rows if r["detected_by_attr_off"]),
            "attr_total": len(attr_rows),
        },
    }
    out_path = REPO_ROOT / "benchmarks" / "round4_ablation_results.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(json.dumps(report["summary"], indent=2))
    print("MDL spec compression:", json.dumps(mdl_spec, indent=2))
    print(f"Saved -> {out_path}")
    return report


if __name__ == "__main__":
    run_ablations()
