"""Round 6 Justification-Preserving Round-Trip Test Suite (OB-R5-02 closure).

Tests:
1. Positive: explicit-justification controlled discourse round-trips through the real
   Lean 4 kernel (`By theorem sq_nonneg` AM-GM chain; `Since <nonzero>` field step).
2. Positive: `Have <h>: <prop>.` grammar parity between the forward discourse frontend
   and the Lambek+DRT rich re-parser (shared-grammar invariant).
3. Adversarial: the sum-of-squares reconstruction requires a STRUCTURAL AM-GM match —
   non-matching goals never receive fabricated intermediate claims.
4. Adversarial: a bare `Therefore <goal>. QED.` without reconstructible steps is never
   presented as a complete derivation (explicit notes + unresolved obligations).
   Round 8 note: the previously-incomplete omega tautology (`r6_linear_no_hyp`) now
   carries a certified linear difference chain (M1, OB-R6-01); the bare-`Therefore`
   guard below still applies to genuinely unreconstructible fragments.
5. Adversarial: corrupted justification propositions are rejected (never PROVED).
6. Adversarial: the `lean-mathlib` registry never emits MORPH-local `Morph.*` names
   (profile-mixing sorryAx-artifact fix); unresolved names fail honestly.
"""

from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from src.morph.ast_nodes import format_prop
from src.morph.env_config import discover_mathlib_workspace
from src.morph.frontends.discourse_frontend import parse_discourse
from src.morph.linguistics.discourse_context import parse_rich_discourse
from src.morph.pipeline import MorphCompiler
from src.morph.passes.theorem_registry import TheoremRegistry
from src.morph.reverse.reverse_pipeline import MorphReverseCompiler

REPO_ROOT = Path(__file__).resolve().parent.parent

_MATHLIB_READY = discover_mathlib_workspace(REPO_ROOT) is not None

TIER_A_SNIPPET = r"""import Mathlib.Tactic
theorem r6_am_gm_2 (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
theorem r6_rat_div_cancel (a b : ℚ) (hb : b ≠ 0) : (a / b) * b = a := by field_simp
theorem r6_sos_mismatch (x y z : ℝ) : 0 ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
theorem r6_linear_no_hyp (n : ℤ) : n < n + 1 := by omega
"""


@unittest.skipUnless(_MATHLIB_READY, "prebuilt local Mathlib workspace unavailable")
class TestRound6JustificationRoundTrip(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.rev = MorphReverseCompiler(REPO_ROOT, profile="lean-mathlib")
        cls.tmpdir = tempfile.TemporaryDirectory()
        cls.lean_path = Path(cls.tmpdir.name) / "r6_justification.lean"
        cls.lean_path.write_text(TIER_A_SNIPPET, encoding="utf-8")
        cls.results = {
            r.extracted.name: r
            for r in cls.rev.decompile_lean_file(
                cls.lean_path, level="exposition", roundtrip=True
            )
        }

    @classmethod
    def tearDownClass(cls) -> None:
        cls.tmpdir.cleanup()

    def test_00_all_declarations_extracted(self) -> None:
        """Guard: every snippet declaration must extract & decode (no vacuous passes)."""
        for name in ("r6_am_gm_2", "r6_rat_div_cancel", "r6_sos_mismatch", "r6_linear_no_hyp"):
            r = self.results[name]
            self.assertTrue(r.extracted.ok, f"{name} extraction failed")
            self.assertTrue(r.decoded.fully_decoded, f"{name} not fully decoded")
            self.assertIsNotNone(r.decoded.conclusion, f"{name} conclusion missing")

    def test_01_am_gm_explicit_chain_roundtrip(self) -> None:
        """AM-GM inequality decompiles to an explicit kernel-checkable discourse chain."""
        r = self.results["r6_am_gm_2"]
        d = r.discourse
        self.assertIn("By theorem sq_nonneg(a - b), h_sos: 0 <= (a - b)^2.", d.controlled_discourse)
        self.assertIn("Have h_expand: (a - b)^2 = a^2 - 2*a*b + b^2.", d.controlled_discourse)
        self.assertIn("Since h_sos, h_expand, h_final:", d.controlled_discourse)
        self.assertTrue(d.justification_complete)
        self.assertEqual(d.discourse_notes, [])
        self.assertTrue(r.trust.round_trip_verified, f"roundtrip={r.roundtrip_status}")
        self.assertTrue(r.trust.derivation_certified)
        self.assertEqual(r.trust.highest_status().value, "ROUND_TRIP_VERIFIED")
        self.assertEqual(r.trust.unresolved_obligations, [])

    def test_02_field_cancellation_roundtrip(self) -> None:
        """Field cancellation decompiles to an explicit nonzero-dependent `Since` step."""
        r = self.results["r6_rat_div_cancel"]
        d = r.discourse
        self.assertIn("Since hb, h_field: ((a / b) * b) = a.", d.controlled_discourse)
        self.assertTrue(d.justification_complete)
        self.assertTrue(r.trust.round_trip_verified, f"roundtrip={r.roundtrip_status}")
        self.assertEqual(r.trust.highest_status().value, "ROUND_TRIP_VERIFIED")

    def test_03_sos_reconstruction_requires_structural_match(self) -> None:
        """A sum-of-squares proof whose goal is NOT the AM-GM fragment gets no c_sos chain."""
        r = self.results["r6_sos_mismatch"]
        ids = [s.step_id for s in r.derivation.all_steps_flat()]
        self.assertTrue(r.derivation.steps, "derivation should reconstruct something")
        self.assertFalse(any(i.startswith("c_sos_") for i in ids), f"fabricated SOS chain: {ids}")
        self.assertTrue(any(s.rule == "certificate" for s in r.derivation.all_steps_flat()),
                        f"expected a generic certificate step, got {ids}")
        self.assertFalse(r.discourse.justification_complete)
        self.assertTrue(any(n.startswith("# [MORPH] derivation note:") for n in r.discourse.controlled_discourse.splitlines()))
        self.assertIn("DERIVATION_NOT_EXPRESSED_IN_DISCOURSE", r.trust.unresolved_obligations)

    def test_04_no_vacuous_qed_without_notes(self) -> None:
        """Every generated discourse either justifies its goal explicitly or carries notes."""
        for name, r in self.results.items():
            d = r.discourse
            if d.justification_complete:
                self.assertEqual(d.discourse_notes, [], f"{name}: complete yet noted")
            else:
                self.assertTrue(d.discourse_notes, f"{name}: incomplete without notes")
                self.assertIn(
                    "DERIVATION_NOT_EXPRESSED_IN_DISCOURSE", r.trust.unresolved_obligations
                )

    def test_05_linear_tautology_roundtrip_is_certified_difference_chain(self) -> None:
        """Round 8 (OB-R6-01): the omega tautology now round-trips as a kernel-checked
        linear difference certificate chain with complete justification.

        Round 6 recorded this target as an incomplete alternative derivation
        (`DERIVATION_NOT_EXPRESSED_IN_DISCOURSE`); M1 statement-driven certificate
        reconstruction discharges that obligation honestly. The emitted chain is a
        `CERTIFIED_ALTERNATIVE_DERIVATION` (it is not a recovery of `omega`'s internal
        execution history) and every claim is individually kernel-checked.
        """
        r = self.results["r6_linear_no_hyp"]
        d = r.discourse
        self.assertIn("Have h_diff: ((n + 1) - n) = 1.", d.controlled_discourse)
        self.assertIn("Since h_diff, h_final: n < (n + 1).", d.controlled_discourse)
        self.assertTrue(d.justification_complete)
        self.assertEqual(d.discourse_notes, [])
        self.assertEqual(r.trust.unresolved_obligations, [])
        self.assertTrue(r.trust.round_trip_verified, f"roundtrip={r.roundtrip_status}")
        self.assertTrue(r.trust.derivation_certified)
        self.assertEqual(r.trust.highest_status().value, "ROUND_TRIP_VERIFIED")


@unittest.skipUnless(_MATHLIB_READY, "prebuilt local Mathlib workspace unavailable")
class TestRound6CorruptedJustification(unittest.TestCase):
    def test_06_corrupted_sos_claim_rejected(self) -> None:
        """A corrupted justification proposition (`^3` instead of `^2`) is never PROVED."""
        corrupted = (
            "Theorem r6_corrupt:\n"
            "Let a, b in Real.\n"
            "Goal: 2 * a * b <= a ^ 2 + b ^ 2.\n"
            "By theorem sq_nonneg(a - b), h_sos: 0 <= (a - b) ^ 3.\n"
            "Have h_expand: (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2.\n"
            "Since h_sos, h_expand, h_final: 2 * a * b <= a ^ 2 + b ^ 2.\n"
            "QED.\n"
        )
        fwd = MorphCompiler(REPO_ROOT, profile="lean-mathlib")
        res = fwd.compile_and_verify(proof_source=corrupted, proof_frontend="discourse", verify=True)
        self.assertNotEqual(res.status.value, "PROVED")
        # The corrupted `have` must surface as a verification error (never silent drift).
        self.assertTrue(
            any(getattr(d, "severity", None) is not None and d.severity.name == "ERROR"
                for d in res.diagnostics),
            f"expected ERROR diagnostics, got {[d.code for d in res.diagnostics]}",
        )

    def test_07_registry_profile_separation(self) -> None:
        """The mathlib registry never resolves MORPH-local names; unknown names fail honestly."""
        reg_m = TheoremRegistry(REPO_ROOT, profile="lean-mathlib")
        entry = reg_m.resolve("sq_nonneg")
        self.assertIsNotNone(entry)
        self.assertNotEqual(entry.module, "MorphRuntime")
        self.assertEqual(entry.lean_name, "sq_nonneg")
        # `am_gm_two` is a MORPH-local name with no Mathlib counterpart: honest failure.
        self.assertIsNone(reg_m.resolve("am_gm_two"))
        # The core profile keeps its verified static registry.
        reg_c = TheoremRegistry(REPO_ROOT, profile="lean-core")
        core_entry = reg_c.resolve("sq_nonneg")
        self.assertIsNotNone(core_entry)
        self.assertEqual(core_entry.lean_name, "Morph.sq_nonneg")


class TestRound6GrammarParity(unittest.TestCase):
    def test_08_have_marker_parses_in_both_parsers(self) -> None:
        """`Have <h>: <prop>.` is accepted by the forward frontend and the rich parser."""
        src = (
            "Theorem r6_have:\n"
            "Let x in Real.\n"
            "Goal: 0 <= x ^ 2.\n"
            "Have h_sq: 0 <= x ^ 2.\n"
            "Since h_sq, h_final: 0 <= x ^ 2.\n"
            "QED.\n"
        )
        fe = parse_discourse(src)
        self.assertIsNotNone(fe.theorem, [d.message for d in fe.diagnostics])
        self.assertFalse([d for d in fe.diagnostics if d.severity.name == "ERROR"])
        rich = parse_rich_discourse(src)
        self.assertTrue(rich.ok, [d.message for d in rich.diagnostics])
        self.assertIsNotNone(rich.theorem)
        # Both parsers must agree on the statement proposition shape.
        self.assertEqual(format_prop(fe.theorem.conclusion), format_prop(rich.theorem.conclusion))


if __name__ == "__main__":
    unittest.main()