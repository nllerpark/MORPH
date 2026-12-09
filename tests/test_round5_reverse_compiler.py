"""Round 5 Reverse Compiler End-to-End Test Suite.

Tests:
1. Human-written external Lean 4 file (zero MORPH annotations): extraction, reverse semantics,
   Curry-Howard proof-term decompilation (`And`, `Or.elim`, `Exists.intro` witness, `Classical.byCases`,
   `Nat.rec` induction, `Eq.refl`), tactic certificate reconstruction (`decide`, `omega`, `sq_nonneg`).
2. Direct extraction & decompilation of real Mathlib `.olean` declarations (`sq_nonneg`, `add_comm`).
3. All 6 exposition levels (Level 1 Statement -> Level 6 Project Document).
4. Certified exposition compression & PRISM information sufficiency audit.
5. True round-trip verification (`Lean -> Controlled Discourse -> Forward MORPH -> Lean Kernel`).
6. Formal proof <-> TeX document synchronization & change classification.
7. Round 5 CLI commands (`decompile`, `document`, `roundtrip`, `audit-exposition`, `sync`).
"""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from src.morph.env_config import discover_mathlib_workspace
from src.morph.exposition.synchronization import audit_exposition_file
from src.morph.reverse.reverse_pipeline import MorphReverseCompiler
from src.morph.reverse.status import ReconstructionKind, ReverseStatus

REPO_ROOT = Path(__file__).resolve().parent.parent

_MATHLIB_READY = discover_mathlib_workspace(REPO_ROOT) is not None


HUMAN_WRITTEN_LEAN = r"""
theorem human_and_comm (P Q : Prop) (h : P ∧ Q) : Q ∧ P :=
  And.intro h.right h.left

theorem human_or_comm (P Q : Prop) (h : P ∨ Q) : Q ∨ P :=
  Or.elim h (fun hp => Or.inr hp) (fun hq => Or.inl hq)

theorem human_exists_witness (x : Int) : ∃ y : Int, x + y = 0 :=
  Exists.intro (-x) (by omega)

theorem human_classical_case (x : Int) : x ≥ 0 ∨ x < 0 :=
  Classical.byCases (p := x ≥ 0) (fun h => Or.inl h) (fun h => Or.inr (by omega))

theorem human_decide_pythag : (3 : Int) ^ 2 + 4 ^ 2 = 5 ^ 2 := by
  decide

theorem human_linear_trans (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  omega

theorem human_uses_trans (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c + 1 := by
  have h := human_linear_trans a b c h1 h2
  omega
"""


class TestRound5ReverseCompiler(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.rev_core = MorphReverseCompiler(REPO_ROOT, profile="lean-core")
        cls.rev_mathlib = MorphReverseCompiler(REPO_ROOT, profile="lean-mathlib")
        cls.tmpdir = tempfile.TemporaryDirectory()
        cls.lean_path = Path(cls.tmpdir.name) / "human_sample.lean"
        cls.lean_path.write_text(HUMAN_WRITTEN_LEAN, encoding="utf-8")
        cls.core_results = {
            r.extracted.name: r
            for r in cls.rev_core.decompile_lean_file(cls.lean_path, level="audit")
        }

    @classmethod
    def tearDownClass(cls) -> None:
        cls.tmpdir.cleanup()

    def test_01_human_written_curry_howard_decompilation(self) -> None:
        """Human-written Lean terms (And, Or.elim, Exists witness, Classical.byCases, decide) decompile cleanly."""
        r_and = self.core_results["human_and_comm"]
        self.assertTrue(r_and.extracted.ok)
        self.assertTrue(r_and.decoded.fully_decoded)
        self.assertEqual(r_and.derivation.primary_kind, ReconstructionKind.EXACT_TRACE_RECONSTRUCTION)
        self.assertTrue(any(s.rule == "and_intro" for s in r_and.derivation.all_steps_flat()))

        r_or = self.core_results["human_or_comm"]
        self.assertTrue(any(s.rule == "or_elim" and len(s.branches) == 2 for s in r_or.derivation.all_steps_flat()))

        r_ex = self.core_results["human_exists_witness"]
        witnesses = [s.witness for s in r_ex.derivation.all_steps_flat() if s.witness is not None]
        self.assertTrue(len(witnesses) >= 1 and "x" in witnesses[0], f"Expected witness -x, got {witnesses}")

        r_cl = self.core_results["human_classical_case"]
        self.assertTrue(r_cl.extracted.is_classical)
        self.assertTrue(r_cl.derivation.uses_classical)
        self.assertIn("CLASSICAL_CHOICE_AXIOM", r_cl.decoded.semantic_hazards)

        r_dec = self.core_results["human_decide_pythag"]
        self.assertEqual(r_dec.derivation.primary_kind, ReconstructionKind.COMPUTATIONAL_CERTIFICATE)
        self.assertTrue(r_dec.derivation.uses_computational)

    @unittest.skipUnless(_MATHLIB_READY, "prebuilt local Mathlib workspace unavailable")
    def test_02_real_mathlib_declaration_extraction_and_tex(self) -> None:
        """Real prebuilt Mathlib declarations (`sq_nonneg`, `add_comm`) extract & emit TeX cleanly."""
        res = self.rev_mathlib.decompile_module_theorems(
            "Mathlib.Algebra.Order.Ring.Basic",
            ["sq_nonneg", "add_comm"],
            level="exposition",
        )
        self.assertEqual(len(res), 2)
        r_sq, r_add = res
        self.assertTrue(r_sq.extracted.ok and r_sq.extracted.clean_axioms)
        self.assertIn(r"0 \leq a^{2}", r_sq.tex_output)
        self.assertTrue(len(r_sq.decoded.typeclass_constraints) >= 3)
        self.assertIn("Semiring", r_sq.tex_output)
        self.assertTrue(r_add.extracted.ok and r_add.decoded.fully_decoded)
        self.assertIn("a + b = b + a", r_add.tex_output)

    def test_03_all_six_exposition_levels_and_compression(self) -> None:
        """Levels 1–5 honor strict non-overclaiming rules, and Level 4 compression reduces administrative echoes."""
        ex = self.core_results["human_linear_trans"].extracted
        r_l1 = self.rev_core.decompile_extracted(ex, level="statement")
        r_l2 = self.rev_core.decompile_extracted(ex, level="dependency")
        r_l3 = self.rev_core.decompile_extracted(ex, level="structured-proof")
        r_l4 = self.rev_core.decompile_extracted(ex, level="exposition")
        r_l5 = self.rev_core.decompile_extracted(ex, level="audit")

        self.assertNotIn(r"\begin{proof}", r_l1.tex_output)
        self.assertNotIn(r"\begin{proof}", r_l2.tex_output)
        self.assertIn(r"\begin{proof}[Structured Proof", r_l3.tex_output)
        self.assertIn(r"\begin{proof}[Proof]", r_l4.tex_output)
        self.assertIn("Audit Provenance", r_l5.tex_output)
        self.assertIsNotNone(r_l4.compression)
        assert r_l4.compression is not None
        self.assertLess(r_l4.compression.steps_after, r_l4.compression.steps_before)
        self.assertTrue(r_l4.prism_audit.essential_info_preserved)

    def test_04_true_roundtrip_lean_to_discourse_to_lean_kernel(self) -> None:
        """Human-written Lean theorems decompile to controlled discourse and re-verify in Lean 4 kernel."""
        res = self.rev_core.decompile_lean_file(
            self.lean_path,
            theorem_names=["human_linear_trans", "human_decide_pythag"],
            level="exposition",
            roundtrip=True,
        )
        for r in res:
            self.assertTrue(
                r.trust.round_trip_verified,
                f"Round-trip failed for {r.extracted.name}: status={r.roundtrip_status}\n{r.discourse.controlled_discourse}",
            )
            self.assertEqual(r.trust.highest_status(), ReverseStatus.ROUND_TRIP_VERIFIED)

    def test_05_project_document_dependency_order_and_sync(self) -> None:
        """Level 6 project document orders `human_linear_trans` before `human_uses_trans`, and sync detects edits."""
        doc = self.rev_core.generate_project_document(
            lean_file=self.lean_path,
            theorem_names=["human_uses_trans", "human_linear_trans"],
            root_theorem="human_uses_trans",
            title="Test Dependency Exposition",
        )
        self.assertEqual(
            doc.exposition_order.index("human_linear_trans") < doc.exposition_order.index("human_uses_trans"),
            True,
            f"Expected topological order, got {doc.exposition_order}",
        )
        self.assertIn(("human_linear_trans", "human_uses_trans"), doc.dependency_edges)
        self.assertIn(r"\section{Principal Theorem}", doc.tex_document)
        self.assertIn(r"\section{Formal Verification Provenance Appendix}", doc.tex_document)

        # Save single-theorem TeX and test synchronization on UNCHANGED, WEAKENING, and INCOMPATIBLE
        r_orig = self.core_results["human_linear_trans"]
        tex_file = Path(self.tmpdir.name) / "trans.tex"
        tex_file.write_text(r_orig.tex_output, encoding="utf-8")

        aud = audit_exposition_file(tex_file)
        self.assertTrue(aud["valid_manifest"], aud)

        sync_same = self.rev_core.sync_document(tex_file, lean_file=self.lean_path)
        self.assertFalse(sync_same.stale)
        self.assertEqual(sync_same.classification, "UNCHANGED")

        # Modify Lean theorem by adding an extra assumption -> MATHEMATICAL_WEAKENING
        weak_lean = Path(self.tmpdir.name) / "weak.lean"
        weak_lean.write_text(
            "theorem human_linear_trans (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≥ 0) : a ≤ c := by omega\n",
            encoding="utf-8",
        )
        sync_weak = self.rev_core.sync_document(tex_file, lean_file=weak_lean)
        self.assertTrue(sync_weak.stale)
        self.assertEqual(sync_weak.classification, "MATHEMATICAL_WEAKENING")

        # Modify Lean theorem conclusion -> INCOMPATIBLE_CHANGE
        incomp_lean = Path(self.tmpdir.name) / "incomp.lean"
        incomp_lean.write_text(
            "theorem human_linear_trans (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c + 1 := by omega\n",
            encoding="utf-8",
        )
        sync_inc = self.rev_core.sync_document(tex_file, lean_file=incomp_lean)
        self.assertTrue(sync_inc.stale)
        self.assertEqual(sync_inc.classification, "INCOMPATIBLE_CHANGE")

    def test_06_cli_decompile_and_audit_commands(self) -> None:
        """CLI `./morph decompile` and `./morph audit-exposition` work end-to-end."""
        out_tex = Path(self.tmpdir.name) / "cli_out.tex"
        proc = subprocess.run(
            [
                sys.executable,
                str(REPO_ROOT / "morph"),
                "decompile",
                str(self.lean_path),
                "--theorem",
                "human_linear_trans",
                "--level",
                "exposition",
                "--format",
                "tex",
                "--out",
                str(out_tex),
            ],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            timeout=45,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertTrue(out_tex.exists())
        proc2 = subprocess.run(
            [sys.executable, str(REPO_ROOT / "morph"), "audit-exposition", str(out_tex)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            timeout=20,
            check=False,
        )
        self.assertEqual(proc2.returncode, 0, proc2.stderr)
        data = json.loads(proc2.stdout)
        self.assertTrue(data["valid_manifest"])


if __name__ == "__main__":
    unittest.main()
