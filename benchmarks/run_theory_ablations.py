#!/usr/bin/env python3
"""Public deterministic runner for MORPH theory-sensitive ablations (Families A & C).

Uses the sanitized frozen specs in ``benchmarks/reproducibility/theory_ablations/``:
  - ``theory_benchmark_v1.sanitized.json``
  - ``theory_benchmark_heldout_v2.json``

Examples:
    # Fast pure-Python bounded DAG sharing & budget check (no Lean invocation):
    python3 benchmarks/run_theory_ablations.py --dag-only

    # Full run including Lean serialized-wire certification (requires lake/lean):
    python3 benchmarks/run_theory_ablations.py
"""
from __future__ import annotations

import argparse
import json
import pathlib
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "src"))

from morph.reverse.dependent_nat_bridge import certify_raw_wire_json_in_lean  # noqa: E402
from morph.reverse.kernel_certificate import _render_kernel_expr_dag  # noqa: E402

ABLA_DIR = REPO_ROOT / "benchmarks" / "reproducibility" / "theory_ablations"


def run_dag_scaling_check() -> dict:
    """Measure scope-safe DAG sharing vs. unshared rendering on synthetic binary DAGs."""
    rows = []
    for depth in (4, 8, 12, 16):
        # Build a canonical shared binary-tree DAG of depth `depth`
        nodes = [
            {"k": "const", "n": "Nat.add", "l": []},
            {"k": "const", "n": "Nat.zero", "l": []},
        ]
        for i in range(depth):
            prev = len(nodes) - 1
            nodes.append({"k": "app", "fn": 0, "args": [prev, prev]})
        dag = {"root": len(nodes) - 1, "nodes": nodes}
        shared = _render_kernel_expr_dag(dag, [], [0], share_threshold=2, minimum_expansion=2)
        unshared = _render_kernel_expr_dag(dag, [], [0], share_threshold=10**9, minimum_expansion=10**9)
        rows.append(
            {
                "depth": depth,
                "dag_nodes": len(nodes),
                "shared_bytes": len(shared.encode("utf-8")),
                "unshared_bytes": len(unshared.encode("utf-8")),
            }
        )
    return {"synthetic_dag_scaling": rows}


def run_heldout_wire_checks() -> dict:
    """Run Lean serialized-wire checks on the held-out v2 negative wire mutations."""
    spec = json.loads((ABLA_DIR / "theory_benchmark_heldout_v2.json").read_text(encoding="utf-8"))
    neg_results = []
    for case in spec.get("wire_negative", []):
        if "wire_json" in case:
            res = certify_raw_wire_json_in_lean(case["wire_json"])
            neg_results.append({"id": case["id"], "accepted": bool(res.accepted), "reason": res.reason})
    return {
        "heldout_v2_suite_id": spec["suite_id"],
        "heldout_v2_wire_valid_count": len(spec.get("wire_valid", [])),
        "heldout_v2_wire_negative_checked": neg_results,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dag-only", action="store_true", help="Run only pure-Python DAG scaling checks (no Lean).")
    args = parser.parse_args()

    out = run_dag_scaling_check()
    if not args.dag_only:
        out.update(run_heldout_wire_checks())
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
