from __future__ import annotations

import tempfile
import time
import tracemalloc
import unittest
from pathlib import Path
from unittest.mock import patch

from src.morph.reverse import kernel_certificate as kc
from src.morph.reverse.lean_environment import ExtractedDeclaration


def _build_binop_diamond(total_nodes: int) -> dict:
    assert total_nodes >= 3
    nodes = [
        {"k": "const", "n": "f", "ls": []},
        {"k": "const", "n": "a", "ls": []},
    ]
    for i in range(2, total_nodes):
        nodes.append({"k": "app", "fn": 0, "args": [i - 1, i - 1]})
    return {"root": total_nodes - 1, "nodes": nodes}


def _build_selfapp_diamond(total_nodes: int, *, open_bvar: bool = False) -> dict:
    assert total_nodes >= 2
    leaf = {"k": "bvar", "i": 0} if open_bvar else {"k": "const", "n": "a", "ls": []}
    nodes = [leaf]
    for i in range(1, total_nodes):
        nodes.append({"k": "app", "fn": i - 1, "args": [i - 1]})
    return {"root": total_nodes - 1, "nodes": nodes}


def _build_open_lam_barrier_diamond(levels: int) -> dict:
    # Distinct lam wrappers around an open outer bvar (index >= levels, never bound
    # by the inner lams) prevent both globally_shared and local_shared from firing
    # even when sizes[root] >= minimum_expansion.
    nodes: list[dict] = [
        {"k": "const", "n": "f", "ls": []},
        {"k": "const", "n": "Nat", "ls": []},
        {"k": "bvar", "i": levels + 1},
    ]
    prev = 2
    for _ in range(levels):
        lam_a = len(nodes)
        nodes.append({"k": "lam", "n": "x", "bi": "default", "dom": 1, "body": prev})
        lam_b = len(nodes)
        nodes.append({"k": "lam", "n": "y", "bi": "default", "dom": 1, "body": prev})
        app_id = len(nodes)
        nodes.append({"k": "app", "fn": 0, "args": [lam_a, lam_b]})
        prev = app_id
    return {"root": prev, "nodes": nodes}


def _dag_to_tree(dag: dict) -> dict:
    nodes = dag["nodes"]

    def expand(idx: int) -> dict:
        node = nodes[idx]
        k = node["k"]
        if k in {"bvar", "const", "nat", "str", "sort"}:
            return dict(node)
        if k == "proj":
            return {"k": "proj", "i": node["i"], "e": expand(node["e"])}
        if k == "app":
            return {"k": "app", "fn": expand(node["fn"]), "args": [expand(a) for a in node["args"]]}
        if k in {"lam", "forall"}:
            return {
                "k": k,
                "n": node.get("n", "x"),
                "bi": node.get("bi", "default"),
                "dom": expand(node["dom"]),
                "body": expand(node["body"]),
            }
        if k == "let":
            return {
                "k": "let",
                "ty": expand(node["ty"]),
                "val": expand(node["val"]),
                "body": expand(node["body"]),
            }
        raise AssertionError(f"unexpected kind {k}")

    return expand(dag["root"])


class TestKernelCertificateDAGBounds(unittest.TestCase):
    def test_adversarial_22_node_binop_diamond_rejects_before_allocation(self) -> None:
        # 22-node binop diamond has sizes[root] = 3,145,726 < minimum_expansion (5,000,000)
        # so sharing is disabled and unguarded rendering expands to 22,020,083 bytes (21.00 MiB).
        dag = _build_binop_diamond(22)
        tracemalloc.start()
        t0 = time.perf_counter()
        with self.assertRaisesRegex(ValueError, "byte budget"):
            kc._render_kernel_expr_dag(dag, [], [0], max_emitted_bytes=10_000_000)
        elapsed = time.perf_counter() - t0
        _, peak_bytes = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        self.assertLess(elapsed, 0.5, f"22-node diamond took {elapsed:.3f}s")
        self.assertLess(peak_bytes, 512 * 1024, f"22-node diamond peaked at {peak_bytes} bytes")

    def test_closed_60_and_100_node_diamonds_compress_under_global_sharing(self) -> None:
        # Above minimum_expansion, closed repeated nodes are globally shared and succeed cleanly.
        for total_nodes in (60, 100):
            dag = _build_binop_diamond(total_nodes)
            rendered = kc._render_kernel_expr_dag(dag, [], [0], max_emitted_bytes=10_000_000)
            self.assertIn("let morph_shared_", rendered)
            self.assertLess(len(rendered.encode("utf-8")), 200_000)

    def test_adversarial_open_22_60_100_selfapp_diamonds_reject_immediately(self) -> None:
        # Open bvar self-application diamonds cannot be shared globally (open) or locally (1 arg).
        for total_nodes in (22, 60, 100):
            dag = _build_selfapp_diamond(total_nodes, open_bvar=True)
            tracemalloc.start()
            t0 = time.perf_counter()
            with self.assertRaisesRegex(ValueError, "byte budget"):
                kc._render_kernel_expr_dag(dag, ["outer_a"], [0], max_emitted_bytes=10_000_000)
            elapsed = time.perf_counter() - t0
            _, peak_bytes = tracemalloc.get_traced_memory()
            tracemalloc.stop()
            self.assertLess(elapsed, 0.5, f"open {total_nodes}-node selfapp took {elapsed:.3f}s")
            self.assertLess(peak_bytes, 512 * 1024)

    def test_adversarial_open_lam_barrier_diamond_rejected_under_sharing(self) -> None:
        # 25 levels -> > 2^25 tree size (> minimum_expansion=5_000_000) so sharing is active,
        # yet distinct lam wrappers over an outer open bvar block both global and local sharing.
        levels = 25
        dag = _build_open_lam_barrier_diamond(levels)
        ctx = [f"outer_{i}" for i in range(levels + 2)]
        tracemalloc.start()
        t0 = time.perf_counter()
        with self.assertRaisesRegex(ValueError, "byte budget|work budget"):
            kc._render_kernel_expr_dag(dag, ctx, [0], max_emitted_bytes=50_000, max_work=100_000)
        elapsed = time.perf_counter() - t0
        _, peak_bytes = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        self.assertLess(elapsed, 1.0)
        self.assertLess(peak_bytes, 2 * 1024 * 1024)

    def test_open_bvar_binary_app_diamond_compresses_when_sharing_enabled(self) -> None:
        # When local sharing can fire inside a single binder scope, a 30-level
        # open diamond compresses linearly and succeeds cleanly.
        nodes: list[dict] = [
            {"k": "const", "n": "f", "ls": []},
            {"k": "const", "n": "Nat", "ls": []},
            {"k": "bvar", "i": 0},
        ]
        prev = 2
        for _ in range(25):
            idx = len(nodes)
            nodes.append({"k": "app", "fn": 0, "args": [prev, prev]})
            prev = idx
        lam_id = len(nodes)
        nodes.append({"k": "lam", "n": "x", "bi": "default", "dom": 1, "body": prev})
        dag = {"root": lam_id, "nodes": nodes}
        rendered = kc._render_kernel_expr_dag(dag, [], [0], share_threshold=1, minimum_expansion=0)
        self.assertIn("let morph_shared_", rendered)
        self.assertLess(len(rendered.encode("utf-8")), 10_000)

    def test_exact_utf8_budget_boundaries_across_node_kinds(self) -> None:
        cases: list[tuple[str, dict, list[str], dict]] = [
            ("const", {"root": 0, "nodes": [{"k": "const", "n": "Nat.zero", "ls": []}]}, [], {}),
            ("nat", {"root": 0, "nodes": [{"k": "nat", "v": 123456}]}, [], {}),
            ("str_unicode", {"root": 0, "nodes": [{"k": "str", "v": "数学🔥"}]}, [], {}),
            (
                "sort",
                {"root": 0, "nodes": [{"k": "sort", "level": {"k": "succ", "of": {"k": "param", "n": "u"}}}]},
                [],
                {},
            ),
            (
                "proj",
                {"root": 1, "nodes": [{"k": "const", "n": "p", "ls": []}, {"k": "proj", "i": 2, "e": 0}]},
                [],
                {},
            ),
            (
                "forall_strict_implicit",
                {
                    "root": 2,
                    "nodes": [
                        {"k": "const", "n": "Nat", "ls": []},
                        {"k": "bvar", "i": 0},
                        {"k": "forall", "n": "a", "bi": "strictImplicit", "dom": 0, "body": 1},
                    ],
                },
                [],
                {},
            ),
            (
                "unicode_ctx_bvar",
                {"root": 0, "nodes": [{"k": "bvar", "i": 0}]},
                ["αβγ"],
                {},
            ),
            (
                "globally_shared",
                {
                    "root": 3,
                    "nodes": [
                        {"k": "const", "n": "f", "ls": []},
                        {"k": "const", "n": "a", "ls": []},
                        {"k": "app", "fn": 0, "args": [1]},
                        {"k": "app", "fn": 0, "args": [2, 2]},
                    ],
                },
                [],
                {"share_threshold": 1, "minimum_expansion": 0},
            ),
        ]
        for label, dag, ctx, extra_kwargs in cases:
            with self.subTest(case=label):
                rendered = kc._render_kernel_expr_dag(dag, ctx, [0], **extra_kwargs)
                exact_bytes = len(rendered.encode("utf-8"))
                # Exact budget == exact_bytes MUST succeed with byte-for-byte identical output.
                rendered_exact = kc._render_kernel_expr_dag(
                    dag, ctx, [0], max_emitted_bytes=exact_bytes, **extra_kwargs
                )
                self.assertEqual(rendered_exact, rendered)
                # Budget == exact_bytes - 1 MUST fail closed.
                with self.assertRaisesRegex(ValueError, "byte budget"):
                    kc._render_kernel_expr_dag(
                        dag, ctx, [0], max_emitted_bytes=exact_bytes - 1, **extra_kwargs
                    )

    def test_deep_linear_chain_iterative_and_depth_cap(self) -> None:
        # 1500-deep proj chain exceeds Python's default recursion limit (~1000)
        # yet succeeds iteratively when max_depth allows it.
        depth = 1500
        nodes: list[dict] = [{"k": "const", "n": "x", "ls": []}]
        for i in range(1, depth):
            nodes.append({"k": "proj", "i": 0, "e": i - 1})
        dag = {"root": depth - 1, "nodes": nodes}
        out = kc._render_kernel_expr_dag(dag, [], [0], max_depth=depth + 10)
        self.assertTrue(out.startswith("(" * 10))
        with self.assertRaisesRegex(ValueError, "bounded depth"):
            kc._render_kernel_expr_dag(dag, [], [0], max_depth=depth - 1)

    def test_deep_tree_render_kernel_expr_iterative_and_depth_cap(self) -> None:
        node: dict = {"k": "const", "n": "x", "ls": []}
        for _ in range(1200):
            node = {"k": "proj", "i": 0, "e": node}
        out = kc._render_kernel_expr(node, [], [0], max_depth=1300)
        self.assertIn("_root_.x", out)
        with self.assertRaisesRegex(ValueError, "bounded depth"):
            kc._render_kernel_expr(node, [], [0], max_depth=100)

    def test_cyclic_self_loop_dangling_and_bool_malformed_dags_rejected(self) -> None:
        bad_dags = [
            # Self-loop
            {"root": 0, "nodes": [{"k": "proj", "i": 0, "e": 0}]},
            # Forward ref / 2-cycle
            {"root": 1, "nodes": [{"k": "proj", "i": 0, "e": 1}, {"k": "proj", "i": 0, "e": 0}]},
            # Dangling ref
            {"root": 0, "nodes": [{"k": "proj", "i": 0, "e": 99}]},
            # Negative ref
            {"root": 0, "nodes": [{"k": "proj", "i": 0, "e": -1}]},
            # Bool as root (Python isinstance(True, int) is True)
            {"root": True, "nodes": [{"k": "const", "n": "a", "ls": []}, {"k": "const", "n": "b", "ls": []}]},
            # Bool as bvar index
            {"root": 0, "nodes": [{"k": "bvar", "i": False}]},
            # Bool as nat literal
            {"root": 0, "nodes": [{"k": "nat", "v": True}]},
            # Negative nat literal
            {"root": 0, "nodes": [{"k": "nat", "v": -5}]},
            # Bool as app fn ref
            {"root": 1, "nodes": [{"k": "const", "n": "a", "ls": []}, {"k": "app", "fn": False, "args": []}]},
        ]
        for dag in bad_dags:
            with self.assertRaises(ValueError):
                kc._render_kernel_expr_dag(dag, ["x"], [0])

    def test_node_edge_level_and_literal_payload_caps(self) -> None:
        # Node cap
        dag3 = {"root": 2, "nodes": [{"k": "const", "n": "a", "ls": []}] * 3}
        with self.assertRaisesRegex(ValueError, "node budget"):
            kc._render_kernel_expr_dag(dag3, [], [0], max_nodes=2)

        # Edge cap (2-node DAG with 50 edges)
        wide_dag = {
            "root": 1,
            "nodes": [
                {"k": "const", "n": "f", "ls": []},
                {"k": "app", "fn": 0, "args": [0] * 49},
            ],
        }
        with self.assertRaisesRegex(ValueError, "edge budget"):
            kc._render_kernel_expr_dag(wide_dag, [], [0], max_edges=20)

        # Huge nat literal rejected via bit-length BEFORE str()
        huge_nat_dag = {"root": 0, "nodes": [{"k": "nat", "v": 10**50000}]}
        t0 = time.perf_counter()
        with self.assertRaisesRegex(ValueError, "byte budget"):
            kc._render_kernel_expr_dag(huge_nat_dag, [], [0], max_emitted_bytes=1000)
        self.assertLess(time.perf_counter() - t0, 0.5)

        # Huge str literal rejected BEFORE json.dumps()
        huge_str_dag = {"root": 0, "nodes": [{"k": "str", "v": "a" * 500_000}]}
        with self.assertRaisesRegex(ValueError, "byte budget"):
            kc._render_kernel_expr_dag(huge_str_dag, [], [0], max_emitted_bytes=1000)

        # Deep universe level chain rejected without RecursionError
        lvl: dict = {"k": "zero"}
        for _ in range(300):
            lvl = {"k": "succ", "of": lvl}
        deep_lvl_dag = {"root": 0, "nodes": [{"k": "sort", "level": lvl}]}
        with self.assertRaisesRegex(ValueError, "universe level"):
            kc._render_kernel_expr_dag(deep_lvl_dag, [], [0])

        # Aliased exponential universe level diamond rejected in bounded time/memory
        alias_lvl: dict = {"k": "param", "n": "u"}
        for _ in range(30):
            alias_lvl = {"k": "max", "a": alias_lvl, "b": alias_lvl}
        alias_lvl_dag = {"root": 0, "nodes": [{"k": "const", "n": "Eq", "ls": [alias_lvl]}]}
        t0 = time.perf_counter()
        with self.assertRaisesRegex(ValueError, "universe level|byte budget"):
            kc._render_kernel_expr_dag(alias_lvl_dag, [], [0])
        self.assertLess(time.perf_counter() - t0, 0.5)

    def test_differential_dag_vs_tree_byte_for_byte_equivalence(self) -> None:
        # Comprehensive valid DAG covering all supported node kinds, binder infos,
        # universe levels, nested scopes, projections, and literals.
        dag = {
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
        }
        tree = _dag_to_tree(dag)
        fresh_dag = [0]
        fresh_tree = [0]
        out_dag = kc._render_kernel_expr_dag(dag, [], fresh_dag)
        out_tree = kc._render_kernel_expr(tree, [], fresh_tree)
        self.assertEqual(out_dag, out_tree)
        self.assertEqual(fresh_dag, fresh_tree)

    def test_replay_bundle_byte_budget_fails_closed_before_lean_verification(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "verification" / "Fixture.lean"
            module = root / "src" / "Fixture.lean"
            source.parent.mkdir(parents=True)
            module.parent.mkdir(parents=True)
            source.write_text("import Lean\nnamespace Fixture\nend Fixture\n")
            module.write_text(source.read_text())

            decl = ExtractedDeclaration(
                name="Fixture.card",
                kind="theorem",
                type_expr={"k": "const", "n": "Prop"},
                type_pp="Prop",
                has_value=True,
                value_expr=None,
                value_expr_dag={"root": 0, "nodes": [{"k": "const", "n": "True.intro", "ls": []}]},
                type_deps=["Prop"],
                proof_deps=["True.intro"],
                transitive_proof_deps=["True.intro"],
                axioms=[],
                clean_axioms=True,
                profile="lean-mathlib",
                toolchain="leanprover/lean4:v4.35.0",
                module_imports=["Lean"],
                source_file=str(source),
                statement_digest="s",
                proof_digest="p",
                dependency_digest="d",
            )
            with patch.object(kc, "extract_declarations", return_value=[decl]) as mock_extract:
                res = kc.reconstruct_and_kernel_check(
                    root,
                    decl,
                    structured_statement=True,
                    max_bundle_bytes=10,
                )
            self.assertFalse(res.succeeded)
            self.assertTrue(any("byte budget" in e for e in res.errors), res.errors)
            # extract_declarations was called ONLY once (for fresh re-extraction), never for verification.
            self.assertEqual(mock_extract.call_count, 1)


if __name__ == "__main__":
    unittest.main()
