from __future__ import annotations

import tempfile
import unittest
from dataclasses import replace
from pathlib import Path
from unittest.mock import patch

from src.morph.reverse import kernel_certificate as kc
from src.morph.ast_nodes import LeanExprSyntaxNode
from src.morph.reverse.lean_environment import ExtractedDeclaration


TARGET_CARD = "Fixture.card"
TARGET_FINSUPP = "Fixture.finsupp_card"


def _extracted(root: Path, name: str, *, type_expr=None, has_value=True, value_expr=None):
    source = root / "verification" / "Fixture.lean"
    return ExtractedDeclaration(
        name=name,
        kind="theorem",
        type_expr=type_expr if type_expr is not None else {"k": "const", "n": "Fixture.Prop"},
        type_pp="Fixture.Prop",
        has_value=has_value,
        value_expr=value_expr if value_expr is not None else {"k": "const", "n": "Fixture.proof"},
        type_deps=["Fixture.Prop"],
        proof_deps=["Fixture.proof"],
        axioms=["propext"],
        clean_axioms=True,
        profile="lean-mathlib",
        toolchain="leanprover/lean4:v4.35.0",
        module_imports=["Lean"],
        source_file=str(source),
        statement_digest="statement-digest",
        proof_digest="proof-digest",
        dependency_digest="dependency-digest",
    )


TARGET_BASIS = "Fixture.basis"


def _basis_type_expr(dictionary: str) -> dict:
    return {
        "k": "app",
        "fn": {"k": "const", "n": "Eq"},
        "args": [
            {"k": "const", "n": "Prop"},
            {
                "k": "app",
                "fn": {"k": "const", "n": "TensorProduct.tmul"},
                "args": [
                    {"k": "const", "n": "Fixture.R"},
                    {"k": "const", "n": "Fixture.ring"},
                    {"k": "const", "n": "Fixture.A"},
                    {"k": "const", "n": "Fixture.B"},
                    {"k": "const", "n": "Fixture.addA"},
                    {"k": "const", "n": "Fixture.addB"},
                    {"k": "const", "n": dictionary},
                    {"k": "const", "n": "Fixture.moduleB"},
                    {"k": "const", "n": "Fixture.one"},
                    {"k": "const", "n": "Fixture.value"},
                ],
            },
            {"k": "const", "n": "Fixture.expected"},
        ],
    }


class TestKernelExprReifier(unittest.TestCase):
    def test_serialized_syntax_roundtrip_and_structural_mutations_fail_closed(self) -> None:
        node = LeanExprSyntaxNode(
            "lam", name="x", binder_info="default", children=(
                LeanExprSyntaxNode("const", name="Nat"),
                LeanExprSyntaxNode("local", local_id="stable-local-7"),
            )
        )
        payload = node.to_dict()
        self.assertEqual(LeanExprSyntaxNode.from_dict(payload), node)

        bad_arity = {**payload, "children": payload["children"][:1]}
        with self.assertRaisesRegex(ValueError, "child count"):
            LeanExprSyntaxNode.from_dict(bad_arity)

        bad_universe = {**payload, "children": [
            payload["children"][0],
            {**payload["children"][1], "levels": ["u"]},
        ]}
        with self.assertRaisesRegex(ValueError, "local identity"):
            LeanExprSyntaxNode.from_dict(bad_universe)

        bad_binder = {**payload, "binder_info": "instance-ish"}
        with self.assertRaisesRegex(ValueError, "binder information"):
            LeanExprSyntaxNode.from_dict(bad_binder)

    def test_serialized_syntax_rejects_unknown_fields_and_negative_indices(self) -> None:
        local = LeanExprSyntaxNode("local", local_id="local-1").to_dict()
        with self.assertRaisesRegex(ValueError, "unknown fields"):
            LeanExprSyntaxNode.from_dict({**local, "scope": 99})
        negative_nat = LeanExprSyntaxNode("nat", value=-1).to_dict()
        with self.assertRaisesRegex(ValueError, "natural literal"):
            LeanExprSyntaxNode.from_dict(negative_nat)

    def test_reifies_debruijn_and_full_constant_application(self) -> None:
        term = {
            "k": "lam",
            "n": "x",
            "bi": "default",
            "dom": {"k": "const", "n": "Nat"},
            "body": {
                "k": "app",
                "fn": {"k": "const", "n": "Eq"},
                "args": [
                    {"k": "const", "n": "Nat"},
                    {"k": "bvar", "i": 0},
                    {"k": "bvar", "i": 0},
                ],
            },
        }
        rendered = kc._render_kernel_expr(term, [], [0])
        self.assertIn("fun (morph_x_0 : _root_.Nat)", rendered)
        self.assertIn("@_root_.Eq _root_.Nat morph_x_0 morph_x_0", rendered)

    def test_rejects_truncated_and_unresolved_terms(self) -> None:
        with self.assertRaisesRegex(ValueError, "unsupported.*depth_limit"):
            kc._render_kernel_expr({"k": "depth_limit"}, [], [0])
        with self.assertRaisesRegex(ValueError, "unresolved de Bruijn"):
            kc._render_kernel_expr({"k": "bvar", "i": 0}, [], [0])

    def test_expr_dag_preserves_scope_and_shares_repeated_siblings(self) -> None:
        dag = {"root": 4, "nodes": [
            {"k": "const", "n": "Fixture.combine", "ls": []},
            {"k": "bvar", "i": 0},
            {"k": "const", "n": "Fixture.large", "ls": [
                {"k": "succ", "of": {"k": "zero"}}
            ]},
            {"k": "app", "fn": 2, "args": [1]},
            {"k": "app", "fn": 0, "args": [3, 3]},
        ]}
        result = kc._render_kernel_expr_dag(dag, ["outer_dictionary"], [0], share_threshold=1, minimum_expansion=0)
        self.assertIn("let morph_shared_0 :=", result)
        self.assertEqual(result.count("morph_shared_0"), 3)
        self.assertIn("outer_dictionary", result)
        self.assertIn("Fixture.large.{(0 + 1)}", result)

    def test_expr_dag_rejects_forward_refs_and_truncation(self) -> None:
        for dag in (
            {"root": 0, "nodes": [{"k": "app", "fn": 1, "args": []}]},
            {"root": 0, "nodes": [{"k": "depth_limit"}]},
        ):
            with self.assertRaises(ValueError):
                kc._render_kernel_expr_dag(dag, [], [0])

    def test_expr_dag_does_not_share_across_distinct_binder_scopes(self) -> None:
        dag = {"root": 7, "nodes": [
            {"k": "const", "n": "Fixture.combine", "ls": []},
            {"k": "const", "n": "Nat", "ls": []},
            {"k": "bvar", "i": 0},
            {"k": "app", "fn": 0, "args": [2, 2]},
            {"k": "lam", "n": "x", "bi": "default", "dom": 1, "body": 3},
            {"k": "lam", "n": "y", "bi": "default", "dom": 1, "body": 3},
            {"k": "app", "fn": 0, "args": [4, 4]},
            {"k": "app", "fn": 0, "args": [5, 6]},
        ]}
        result = kc._render_kernel_expr_dag(dag, [], [0], share_threshold=1, minimum_expansion=0)
        self.assertIn("morph_x_", result)
        self.assertRegex(result, r"morph_y_\d+ morph_y_\d+")

    def test_expr_dag_open_let_is_not_reused_under_new_binder(self) -> None:
        dag = {"root": 6, "nodes": [
            {"k": "const", "n": "Fixture.combine", "ls": []},
            {"k": "bvar", "i": 0},
            {"k": "const", "n": "Fixture.f", "ls": []},
            {"k": "app", "fn": 2, "args": [1]},
            {"k": "const", "n": "Nat", "ls": []},
            {"k": "lam", "n": "x", "bi": "default", "dom": 4, "body": 3},
            {"k": "app", "fn": 0, "args": [3, 3, 5]},
        ]}
        result = kc._render_kernel_expr_dag(dag, ["outer_dictionary"], [0], share_threshold=1, minimum_expansion=0)
        self.assertIn("let morph_shared_", result)
        self.assertIn("Fixture.f outer_dictionary", result)
        self.assertRegex(result, r"Fixture\.f morph_x_\d+")


class TestFailClosedCertificateInputs(unittest.TestCase):
    def setUp(self) -> None:
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name)
        source = self.root / "verification" / "Fixture.lean"
        module = self.root / "src" / "Fixture.lean"
        source.parent.mkdir(parents=True)
        module.parent.mkdir(parents=True)
        source.write_text("import Lean\nnamespace Fixture\nend Fixture\n")
        module.write_text(source.read_text())

    def tearDown(self) -> None:
        self.temp.cleanup()

    def _fresh_pair(self, first: ExtractedDeclaration) -> list[ExtractedDeclaration]:
        second = replace(first, name=TARGET_FINSUPP)
        third = replace(
            first,
            name=TARGET_BASIS,
        )
        return [first, second, third]

    def test_mutated_tensor_dictionary_is_rejected(self) -> None:
        actual = _extracted(self.root, TARGET_BASIS, type_expr=_basis_type_expr("Fixture.moduleA"))
        wrong_expr = _basis_type_expr("Fixture.wrongModuleA")
        mutated = replace(actual, type_expr=wrong_expr)
        fresh = [
            _extracted(self.root, TARGET_CARD),
            _extracted(self.root, TARGET_FINSUPP),
            actual,
        ]
        with patch.object(kc, "extract_declarations", return_value=fresh):
            result = kc.reconstruct_and_kernel_check(self.root, mutated, bundle=fresh)
        self.assertFalse(result.succeeded)
        self.assertIn("statement expression", result.errors[0])

    def test_missing_proof_is_rejected_before_lean(self) -> None:
        missing = _extracted(self.root, TARGET_CARD, has_value=False, value_expr=None)
        with patch.object(kc, "extract_declarations") as extract:
            result = kc.reconstruct_and_kernel_check(self.root, missing)
        self.assertFalse(result.succeeded)
        self.assertIn("no proof term", result.errors[0])
        extract.assert_not_called()

    def test_mutated_statement_is_rejected_against_fresh_extraction(self) -> None:
        actual = _extracted(self.root, TARGET_CARD)
        mutated = replace(actual, statement_digest="tampered-statement")
        fresh = self._fresh_pair(actual)
        with patch.object(kc, "extract_declarations", return_value=fresh):
            result = kc.reconstruct_and_kernel_check(self.root, mutated, bundle=fresh)
        self.assertFalse(result.succeeded)
        self.assertIn("statement digest", result.errors[0])

    def test_mutated_proof_dag_is_rejected_against_fresh_extraction(self) -> None:
        dag = {"root": 0, "nodes": [{"k": "const", "n": "True.intro", "ls": []}]}
        actual = replace(
            _extracted(self.root, TARGET_CARD),
            value_expr=None,
            value_expr_dag=dag,
            proof_expr_hash="lean-expr-hash",
            proof_digest="fresh-dag-digest",
        )
        mutated = replace(
            actual,
            value_expr_dag={"root": 0, "nodes": [{"k": "const", "n": "False.elim", "ls": []}]},
        )
        with patch.object(kc, "extract_declarations", return_value=[actual]):
            with self.assertRaisesRegex(ValueError, "mutated proof Expr DAG"):
                kc._reextract_bundle(self.root, [mutated])

    def test_wrong_dictionary_or_mutated_expression_is_rejected(self) -> None:
        actual = _extracted(
            self.root,
            TARGET_CARD,
            type_expr={"k": "app", "fn": {"k": "const", "n": "Fintype.card"}, "args": [
                {"k": "const", "n": "Fixture.Carrier"},
                {"k": "const", "n": "Fixture.rightInstance"},
            ]},
        )
        wrong_dictionary = replace(
            actual,
            type_expr={"k": "app", "fn": {"k": "const", "n": "Fintype.card"}, "args": [
                {"k": "const", "n": "Fixture.Carrier"},
                {"k": "const", "n": "Fixture.wrongInstance"},
            ]},
        )
        fresh = self._fresh_pair(actual)
        with patch.object(kc, "extract_declarations", return_value=fresh):
            result = kc.reconstruct_and_kernel_check(self.root, wrong_dictionary, bundle=fresh)
        self.assertFalse(result.succeeded)
        self.assertIn("statement expression", result.errors[0])

    def test_forged_or_mutated_receipts_are_rejected(self) -> None:
        payload = dict(
            declaration=TARGET_CARD,
            source_statement_digest="s",
            emitted_statement_hash="e",
            source_proof_digest="p",
            source_dependency_digest="d",
            replayed_dependencies=(),
            emitted_dependencies=(),
            axioms=("sorryAx",),
            toolchain="leanprover/lean4:v4.35.0",
            source_file_sha256="f",
            generated_file_sha256="g",
            lean_exit_code=0,
        )
        receipt = kc.KernelCertificateReceipt(
            **payload,
            _seal=kc._CERTIFICATE_SEAL,
            _integrity=kc._sha(payload),
        )
        self.assertFalse(kc.validate_kernel_receipt(receipt))
        self.assertFalse(kc.validate_kernel_receipt(replace(receipt, lean_exit_code=0)))
        self.assertFalse(kc.validate_kernel_receipt(receipt.to_dict()))


class TestTransitiveDependencyCache(unittest.TestCase):
    def setUp(self) -> None:
        self.temp = tempfile.TemporaryDirectory()
        kc._TRANSITIVE_DEPENDENCY_CACHE.clear()
        source = Path(self.temp.name) / "verification" / "Fixture.lean"
        source.parent.mkdir(parents=True)
        source.write_text("import Lean\nnamespace Fixture\nend Fixture\n")
        self.declaration = ExtractedDeclaration(
            name="Fixture.root",
            kind="theorem",
            type_expr={"k": "const", "n": "Prop"},
            type_pp="Prop",
            has_value=True,
            value_expr={"k": "const", "n": "Fixture.proof"},
            proof_deps=["Fixture.proof"],
            axioms=["propext"],
            statement_digest="s1",
            proof_digest="p1",
            dependency_digest="d1",
            source_file=str(source),
        )

    def tearDown(self) -> None:
        kc._TRANSITIVE_DEPENDENCY_CACHE.clear()
        self.temp.cleanup()

    def test_environment_and_declaration_digests_invalidate_cache(self) -> None:
        key = kc._transitive_cache_key("env-a", self.declaration)
        kc._write_transitive_cache(key, ["Fixture.proof", "Fixture.shared"])
        self.assertEqual(
            kc._read_transitive_cache(key, self.declaration),
            ["Fixture.proof", "Fixture.shared"],
        )
        self.assertIsNone(kc._read_transitive_cache(kc._transitive_cache_key("env-b", self.declaration), self.declaration))
        changed = replace(self.declaration, proof_digest="changed-proof")
        self.assertIsNone(kc._read_transitive_cache(kc._transitive_cache_key("env-a", changed), changed))

    def test_environment_fingerprint_binds_source_and_imports(self) -> None:
        source = self.declaration.source_file
        # Fingerprints are path/content sensitive and cannot reuse an entry
        # after the pinned source or module import list changes.
        root = Path(source).parents[1]
        root.mkdir(parents=True, exist_ok=True)
        Path(source).write_text("import Lean\nnamespace Fixture\nend Fixture\n")
        first = kc._environment_digest(root, Path(source), "lean-mathlib", ["Lean"])
        second = kc._environment_digest(root, Path(source), "lean-mathlib", ["Lean", "Mathlib"])
        Path(source).write_text("import Lean\nnamespace Fixture\ndef changed := 1\nend Fixture\n")
        third = kc._environment_digest(root, Path(source), "lean-mathlib", ["Lean"])
        self.assertNotEqual(first, second)
        self.assertNotEqual(first, third)

    def test_forged_cache_entry_and_omitted_direct_dependency_fail_closed(self) -> None:
        key = kc._transitive_cache_key("env-a", self.declaration)
        kc._write_transitive_cache(key, ["Fixture.proof", "Fixture.shared"])
        _seal, payload, integrity = kc._TRANSITIVE_DEPENDENCY_CACHE[key]
        payload["closure"] = ["Fixture.shared"]
        self.assertIsNone(kc._read_transitive_cache(key, self.declaration))
        self.assertNotIn(key, kc._TRANSITIVE_DEPENDENCY_CACHE)
        self.assertNotEqual(integrity, kc._sha(payload))
        payload = {"key": key, "closure": ["Fixture.shared"]}
        kc._TRANSITIVE_DEPENDENCY_CACHE[key] = (kc._TRANSITIVE_CACHE_SEAL, payload, kc._sha(payload))
        self.assertIsNone(kc._read_transitive_cache(key, self.declaration))
        kc._TRANSITIVE_DEPENDENCY_CACHE[key] = (object(), payload, kc._sha(payload))
        self.assertIsNone(kc._read_transitive_cache(key, self.declaration))

    def test_bounded_dag_node_limit_and_byte_budget_fail_closed(self) -> None:
        from src.morph.reverse.lean_environment import (
            MAX_ALLOWED_DAG_NODES,
            MAX_ALLOWED_VALUE_DEPTH,
            extract_declarations,
        )

        # Out-of-bounds budgets must be rejected immediately
        with self.assertRaises(ValueError):
            extract_declarations(["x"], Path.cwd(), value_depth=0)
        with self.assertRaises(ValueError):
            extract_declarations(["x"], Path.cwd(), value_depth=MAX_ALLOWED_VALUE_DEPTH + 1)
        with self.assertRaises(ValueError):
            extract_declarations(["x"], Path.cwd(), max_dag_nodes=0)
        with self.assertRaises(ValueError):
            extract_declarations(["x"], Path.cwd(), max_dag_nodes=MAX_ALLOWED_DAG_NODES + 1)

        # node_limit sentinel in DAG fails closed
        truncated_dag = {"root": 0, "nodes": [{"k": "node_limit"}]}
        with self.assertRaisesRegex(ValueError, "node_limit"):
            kc._render_kernel_expr_dag(truncated_dag, [], [0])

        # Tight emitted byte budget fails closed
        small_dag = {"root": 0, "nodes": [{"k": "const", "n": "Nat.zero", "ls": []}]}
        with self.assertRaisesRegex(ValueError, "byte budget"):
            kc._render_kernel_expr_dag(small_dag, [], [0], max_emitted_bytes=2)


if __name__ == "__main__":
    unittest.main()
