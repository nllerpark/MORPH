"""Comprehensive executable test suite for MORPH Round 1.

Covers:
- Python, TeX, and Controlled Mathematical Discourse frontends
- Bidirectional type checking & division-obligation detection
- Scoped dependency analysis & topological scheduling
- Statement preservation checker (including mutation detection)
- All 12 positive benchmarks (A–L) verified by the actual Lean 4 compiler
- All 7 negative tests (N1–N7) properly rejected / reported as OPEN or TESTED
- Multi-frontend independence (Python + Discourse + TeX -> identical statement hash & PROVED)
- Bounded local repair of a single failing IR node
- CLI (`parse`, `lower`, `compile`, `verify`, `explain`, `protocol`) and local-LLM JSON protocol
"""

from __future__ import annotations

import json
import subprocess
import tempfile
import unittest
from pathlib import Path

from benchmarks.suite import NEGATIVE_TESTS, POSITIVE_BENCHMARKS
from src.morph.diagnostics import ProofStatus
from src.morph.pipeline import MorphCompiler
from src.morph.protocol import process_submission

REPO_ROOT = Path(__file__).resolve().parents[1]


class TestMorphBenchmarksAndCore(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.compiler = MorphCompiler(REPO_ROOT)

    def test_all_positive_benchmarks_A_through_L(self) -> None:
        """Every benchmark A–L must compile, preserve its TeX statement, pass axiom audit, and reach PROVED."""
        for case in POSITIVE_BENCHMARKS:
            with self.subTest(benchmark=f"{case.id}: {case.category}"):
                res = self.compiler.compile_and_verify(
                    proof_source=case.python_proof,
                    proof_frontend="python",
                    proof_filename=f"bench_{case.id}.py",
                    statement_source=case.tex_statement,
                    statement_frontend="tex",
                    statement_filename=f"bench_{case.id}.tex",
                    verify=True,
                )
                self.assertEqual(
                    res.status,
                    ProofStatus.PROVED,
                    msg=f"Benchmark {case.id} failed: {[d.to_dict() for d in res.diagnostics]}\nLean:\n{res.lean_code}",
                )
                self.assertIsNotNone(res.statement_check)
                assert res.statement_check is not None
                self.assertTrue(res.statement_check.preserved)
                self.assertIsNotNone(res.axiom_audit)
                assert res.axiom_audit is not None
                self.assertTrue(res.axiom_audit.clean)
                self.assertEqual(res.axiom_audit.forbidden_axioms, [])
                self.assertEqual(res.axiom_audit.forbidden_tokens, [])

    def test_multi_frontend_independence_discourse_and_python(self) -> None:
        """Equivalent Python and Controlled Mathematical Discourse proofs yield identical normalized statements and PROVED Lean output."""
        for case in POSITIVE_BENCHMARKS:
            if case.discourse_proof is None:
                continue
            with self.subTest(benchmark=case.id):
                py_res = self.compiler.compile_and_verify(
                    proof_source=case.python_proof,
                    proof_frontend="python",
                    statement_source=case.tex_statement,
                    statement_frontend="tex",
                    verify=True,
                )
                disc_res = self.compiler.compile_and_verify(
                    proof_source=case.discourse_proof,
                    proof_frontend="discourse",
                    statement_source=case.tex_statement,
                    statement_frontend="tex",
                    verify=True,
                )
                self.assertEqual(py_res.status, ProofStatus.PROVED)
                self.assertEqual(
                    disc_res.status,
                    ProofStatus.PROVED,
                    msg=f"Discourse failed for {case.id}: {[d.to_dict() for d in disc_res.diagnostics]}",
                )
                assert py_res.ir is not None and disc_res.ir is not None
                self.assertEqual(
                    py_res.ir.canonical_statement_hash(),
                    disc_res.ir.canonical_statement_hash(),
                )

    def test_all_negative_cases_N1_through_N7(self) -> None:
        """All 7 negative tests must NEVER be PROVED and must produce the expected diagnostic code."""
        for ncase in NEGATIVE_TESTS:
            with self.subTest(negative=f"{ncase.id}: {ncase.title}"):
                res = self.compiler.compile_and_verify(
                    proof_source=ncase.proof_source,
                    proof_frontend=ncase.proof_frontend,
                    statement_source=ncase.statement_source,
                    statement_frontend=ncase.statement_frontend,
                    verify=True,
                )
                self.assertNotEqual(res.status, ProofStatus.PROVED)
                codes = [d.code for d in res.diagnostics]
                self.assertTrue(
                    any(c in ncase.expected_codes for c in codes),
                    msg=f"Negative test {ncase.id} got codes {codes}, expected one of {ncase.expected_codes}",
                )

    def test_float_literal_rejected(self) -> None:
        src = """
def bad_float(x: Real) -> Prop:
    h1 = have(x + 0.5 == x + 0.5)
    return x + 0.5 == x + 0.5
"""
        res = self.compiler.compile_and_verify(src, proof_frontend="python", verify=True)
        self.assertEqual(res.status, ProofStatus.OPEN)
        self.assertIn("FLOAT_IN_PROOF", [d.code for d in res.diagnostics])

    def test_circular_proof_dependency_rejected(self) -> None:
        src = """
def circular_dep(a: Int) -> Prop:
    h1 = have(a == a, using=[h2])
    h2 = have(a == a, using=[h1])
    return a == a
"""
        res = self.compiler.compile_and_verify(src, proof_frontend="python", verify=True)
        self.assertEqual(res.status, ProofStatus.OPEN)
        self.assertIn("CIRCULAR_DEPENDENCY", [d.code for d in res.diagnostics])

    def test_statement_weakening_and_substitution_rejected(self) -> None:
        tex_stmt = r"\forall a, b \in \mathbb{R}, 2ab \le a^2 + b^2"
        weakened_py = """
def weakened(a: Real, b: Real) -> Prop:
    h_extra = assume(0 <= a)
    h1 = have(2 * a * b <= a ** 2 + b ** 2)
    return 2 * a * b <= a ** 2 + b ** 2
"""
        res = self.compiler.compile_and_verify(
            weakened_py,
            proof_frontend="python",
            statement_source=tex_stmt,
            statement_frontend="tex",
            verify=True,
        )
        self.assertEqual(res.status, ProofStatus.OPEN)
        self.assertIn("STATEMENT_MISMATCH", [d.code for d in res.diagnostics])

    def test_dependency_based_scheduling_reorders_out_of_order_steps(self) -> None:
        """Proof steps declared out of dependency order are scheduled topologically and verified."""
        src = """
def scheduled_proof(a: Real, b: Real) -> Prop:
    h3 = have(0 <= a ** 2 - 2 * a * b + b ** 2, using=[h1, h2])
    h2 = have((a - b) ** 2 == a ** 2 - 2 * a * b + b ** 2)
    h1 = have(0 <= (a - b) ** 2)
    h4 = have(2 * a * b <= a ** 2 + b ** 2, using=[h3])
    return 2 * a * b <= a ** 2 + b ** 2
"""
        res = self.compiler.compile_and_verify(src, proof_frontend="python", verify=True)
        self.assertEqual(
            res.status,
            ProofStatus.PROVED,
            msg=f"Scheduled proof failed: {[d.to_dict() for d in res.diagnostics]}",
        )
        assert res.ir is not None
        names = [getattr(n, "proof_name", "") for n in res.ir.nodes]
        self.assertLess(names.index("h1"), names.index("h3"))
        self.assertLess(names.index("h2"), names.index("h3"))
        self.assertLess(names.index("h3"), names.index("h4"))

    def test_bounded_local_repair_fixes_single_node(self) -> None:
        """A nonlinear step tagged with `by='omega'` is locally repaired to `grind` without regenerating the proof."""
        src = """
def local_repair_demo(a: Int, b: Int) -> Prop:
    h1 = have((a + b) ** 2 == a ** 2 + 2 * a * b + b ** 2, by="omega")
    return (a + b) ** 2 == a ** 2 + 2 * a * b + b ** 2
"""
        res = self.compiler.compile_and_verify(src, proof_frontend="python", verify=True)
        self.assertEqual(res.status, ProofStatus.PROVED)
        self.assertGreaterEqual(len(res.repairs_applied), 1)
        self.assertEqual(res.repairs_applied[0].previous_rule, "omega")
        self.assertEqual(res.repairs_applied[0].new_rule, "grind")

    def test_source_mapped_diagnostic_points_to_python_line(self) -> None:
        src = """def bad_step(x: Int) -> Prop:
    h1 = have(x == x)
    h2 = have(x + 1 == x, by="omega")
    return x + 1 == x
"""
        res = self.compiler.compile_and_verify(
            src, proof_frontend="python", proof_filename="bad_step.py", verify=True
        )
        self.assertEqual(res.status, ProofStatus.OPEN)
        mapped = [d for d in res.diagnostics if d.span is not None and d.ir_node_id is not None]
        self.assertTrue(len(mapped) >= 1)
        self.assertEqual(mapped[0].span.file, "bad_step.py")
        self.assertEqual(mapped[0].span.line, 3)

    def test_local_llm_json_protocol(self) -> None:
        req = {
            "proof_source": POSITIVE_BENCHMARKS[1].python_proof,
            "proof_frontend": "python",
            "statement_source": POSITIVE_BENCHMARKS[1].tex_statement,
            "statement_frontend": "tex",
            "verify": True,
        }
        resp = process_submission(req, repo_root=REPO_ROOT)
        self.assertEqual(resp["status"], "PROVED")
        self.assertEqual(resp["protocol_version"], "morph-protocol/1.0")
        self.assertEqual(resp["local_repair_requests"], [])

        # And a failing request returns targeted local_repair_requests
        bad_req = {
            "proof_source": NEGATIVE_TESTS[1].proof_source,
            "proof_frontend": "python",
            "statement_source": NEGATIVE_TESTS[1].statement_source,
            "statement_frontend": "tex",
            "verify": True,
        }
        bad_resp = process_submission(bad_req, repo_root=REPO_ROOT)
        self.assertEqual(bad_resp["status"], "OPEN")
        self.assertTrue(len(bad_resp["local_repair_requests"]) >= 1)
        self.assertEqual(bad_resp["local_repair_requests"][0]["error_code"], "MISSING_PROOF_OBLIGATION")

    def test_cli_end_to_end(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            stmt = td_path / "thm.tex"
            proof = td_path / "proof.py"
            lean_out = td_path / "out.lean"
            diag_json = td_path / "diag.json"

            stmt.write_text(POSITIVE_BENCHMARKS[1].tex_statement, encoding="utf-8")
            proof.write_text(POSITIVE_BENCHMARKS[1].python_proof, encoding="utf-8")

            p1 = subprocess.run(
                [str(REPO_ROOT / "morph"), "parse", str(stmt)],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p1.returncode, 0, msg=p1.stderr)

            p2 = subprocess.run(
                [str(REPO_ROOT / "morph"), "lower", str(proof), "--statement", str(stmt)],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p2.returncode, 0, msg=p2.stderr)
            self.assertIn("morph.theorem", p2.stdout)

            p3 = subprocess.run(
                [
                    str(REPO_ROOT / "morph"),
                    "compile",
                    str(proof),
                    "--statement",
                    str(stmt),
                    "--out",
                    str(lean_out),
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p3.returncode, 0, msg=p3.stderr)
            self.assertTrue(lean_out.exists())

            p4 = subprocess.run(
                [
                    str(REPO_ROOT / "morph"),
                    "verify",
                    str(proof),
                    "--statement",
                    str(stmt),
                    "--diagnostics-out",
                    str(diag_json),
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p4.returncode, 0, msg=p4.stdout + p4.stderr)
            self.assertIn("Status:  PROVED", p4.stdout)
            self.assertTrue(diag_json.exists())

            p5 = subprocess.run(
                [str(REPO_ROOT / "morph"), "explain", str(diag_json)],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p5.returncode, 0, msg=p5.stderr)
            self.assertIn("Status: PROVED", p5.stdout)


if __name__ == "__main__":
    unittest.main()
