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
    from tempfile import TemporaryDirectory
    from morph.reverse.reverse_pipeline import MorphReverseCompiler
    from morph.ast_nodes import LeanExprSyntaxNode as Node
    from morph.reverse.dependent_nat_bridge import canonical_wire_json

    valid_results = []
    with TemporaryDirectory() as directory:
        compiler = MorphReverseCompiler(repo_root=REPO_ROOT, profile="lean-core")
        for case in spec["wire_valid"]:
            path = pathlib.Path(directory) / (case["decl_name"] + ".lean")
            path.write_text(case["lean_source"], encoding="utf-8")
            results = compiler.decompile_lean_file(path, theorem_names=[case["decl_name"]])
            cert = results[0].serialized_wire_certificate if len(results) == 1 else None
            valid_results.append({"id": case["id"], "accepted": bool(cert and cert["accepted"])})

    def const(name, levels=()):
        return Node("const", name=name, levels=levels)
    def nat(value):
        return Node("nat", value=value)
    def app(head, *args):
        return Node("app", children=(head, *args))
    def literal(value, instance_value):
        return app(const("OfNat.ofNat", ("0",)), const("Nat"), nat(value),
                   app(const("instOfNatNat"), nat(instance_value)))
    def hadd(levels, instance):
        return app(const("HAdd.hAdd", levels), const("Nat"), const("Nat"),
                   const("Nat"), instance, nat(2), nat(3))
    good_instance = app(const("instHAdd", ("0",)), const("Nat"), const("instAddNat"))
    mutations = {
        "mismatched_ofnat_val": (literal(2, 2), literal(2, 3)),
        "wrong_hadd_levels": (hadd(("0", "0", "0"), good_instance), hadd(("1", "0", "0"), good_instance)),
        "wrong_hadd_inst": (hadd(("0", "0", "0"), good_instance), hadd(("0", "0", "0"), const("instAddNat"))),
    }
    neg_results = []
    for case in spec["wire_negative"]:
        good, bad = mutations[case["kind"]]
        control = certify_raw_wire_json_in_lean(canonical_wire_json(good), REPO_ROOT)
        res = certify_raw_wire_json_in_lean(canonical_wire_json(bad), REPO_ROOT)
        neg_results.append({"id": case["id"], "accepted": res.accepted,
                            "control_accepted": control.accepted,
                            "rejected": res.lean_exit_code == 0 and res.reason == "wire_rejected_by_lean_checker",
                            "reason": res.reason})
    if not all(row["accepted"] for row in valid_results):
        raise RuntimeError(f"heldout valid certification failed: {valid_results}")
    if not all(row["control_accepted"] and row["rejected"] for row in neg_results):
        raise RuntimeError(f"heldout negative certification failed: {neg_results}")
    return {
        "heldout_v2_suite_id": spec["suite_id"],
        "heldout_v2_wire_valid_count": len(valid_results),
        "heldout_v2_wire_valid_checked": valid_results,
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
