"""Round 8 Certificate-Reconstruction Test Suite (M1, OB-R6-01 closure).

Tests:
1. Polynomial normal-form engine goldens for the benchmark ring identities
   (elem_01..elem_06), exact resource/exponent guards, binder-type guards,
   negative-leading-coefficient rendering, and semantic parse-back fidelity
   through the real forward discourse frontend.
2. Linear difference-certificate engine goldens (elem_14, elem_15), the full
   orientation table, sound-but-incomplete non-constant differences, and
   binder guards (Nat / ground / non-Int exclusion).
3. Statement-driven decoder helper (`reconstruct_statement_certificate`):
   ring-chain and omega-chain construction plus honest rejections.
4. Discourse-generator integrity gates: corrupted or inconsistent certificate
   data never produces a chain; it falls through to the honest note path.
5. Kernel round trips (`_MATHLIB_READY`-guarded): elem_01 ring chain and
   elem_14 difference chain are complete, justified, and round-trip verified;
   hypothesis-bearing omega targets are untouched; Nat binders never receive
   a statement-driven chain.
"""

from __future__ import annotations

import copy
import tempfile
import unittest
from pathlib import Path

from src.morph.ast_nodes import (
    Assumption,
    BinOp,
    BoolLit,
    Binder,
    CallExpr,
    Compare,
    Expr,
    IntLit,
    LambdaExpr,
    RatLit,
    Var,
    format_prop,
)
from src.morph.env_config import discover_mathlib_workspace
from src.morph.frontends.discourse_frontend import parse_discourse
from src.morph.linguistics.discourse_generation import generate_discourse_from_derivation
from src.morph.reverse.certificate_decoder import reconstruct_statement_certificate
from src.morph.reverse.expression_decoder import DecodedStatement
from src.morph.reverse.normal_form import (
    DifferenceCertificate,
    linear_difference_certificate,
    polynomial_of,
    render_difference_claim,
    render_polynomial,
    render_ring_lhs_claim,
    render_ring_rhs_claim,
    ring_binder_types_supported,
    ring_normal_form_pair,
)
from src.morph.reverse.proof_term_decoder import DerivStep, ScopedDerivation
from src.morph.reverse.reverse_pipeline import MorphReverseCompiler
from src.morph.reverse.status import ReconstructionKind
from src.morph.types import COMPLEX, INT, NAT, RAT, REAL

REPO_ROOT = Path(__file__).resolve().parent.parent

_MATHLIB_READY = discover_mathlib_workspace(REPO_ROOT) is not None

RT_SNIPPET = r"""import Mathlib.Tactic
theorem r8_rt_sq_sum (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
theorem r8_rt_succ_lt (n : ℤ) : n < n + 1 := by omega
theorem r8_rt_odd_ne (n : ℤ) : 2 * n + 1 ≠ 2 * n := by omega
theorem r8_rt_trans (a b c : ℤ) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by omega
theorem r8_rt_nat_succ_le (n : ℕ) : n ≤ n + 1 := by omega
"""


def _v(name: str) -> Var:
    return Var(name)


def _i(k: int) -> IntLit:
    return IntLit(k)


def _add(l: Expr, r: Expr) -> BinOp:
    return BinOp("add", l, r)


def _sub(l: Expr, r: Expr) -> BinOp:
    return BinOp("sub", l, r)


def _mul(l: Expr, r: Expr) -> BinOp:
    return BinOp("mul", l, r)


def _pow(b: Expr, e: int) -> BinOp:
    return BinOp("pow", b, _i(e))


def _deriv_step(cs) -> DerivStep:
    """Mirror the proof_term_decoder conversion of a reconstructed cert step."""
    return DerivStep(
        step_id=cs.step_id,
        rule="certificate",
        kind=cs.kind,
        scope_id=0,
        statement=cs.claim,
        justification=cs.justification,
        cited_theorems=list(cs.cited_theorems),
        is_classical=cs.is_classical,
        is_computational=cs.is_computational,
        sos_base=cs.sos_base,
        field_deps=list(cs.field_deps),
        normal_form_data=cs.normal_form_data,
        difference_data=cs.difference_data,
    )


# ---------------------------------------------------------------------------
# 1. Polynomial normal-form engine
# ---------------------------------------------------------------------------


class TestPolynomialEngine(unittest.TestCase):
    def test_ring_goldens_elem_01_to_06(self) -> None:
        a, b, c, d = _v("a"), _v("b"), _v("c"), _v("d")
        goldens = {
            "elem_01": (_pow(_add(a, b), 2), _add(_add(_pow(a, 2), _mul(_mul(_i(2), a), b)), _pow(b, 2)),
                        "a ^ 2 + 2 * a * b + b ^ 2"),
            "elem_02": (_pow(_sub(a, b), 2), _add(_sub(_pow(a, 2), _mul(_mul(_i(2), a), b)), _pow(b, 2)),
                        "a ^ 2 - 2 * a * b + b ^ 2"),
            "elem_03": (_mul(_add(a, b), _sub(a, b)), _sub(_pow(a, 2), _pow(b, 2)),
                        "a ^ 2 - b ^ 2"),
            "elem_04": (_pow(_add(a, b), 3),
                        _add(_add(_add(_pow(a, 3), _mul(_mul(_i(3), _pow(a, 2)), b)),
                                   _mul(_mul(_i(3), a), _pow(b, 2))), _pow(b, 3)),
                        "a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3"),
            "elem_05": (_sub(_pow(a, 3), _pow(b, 3)),
                        _mul(_sub(a, b), _add(_add(_pow(a, 2), _mul(a, b)), _pow(b, 2))),
                        "a ^ 3 - b ^ 3"),
            "elem_06": (_mul(_add(_pow(a, 2), _pow(b, 2)), _add(_pow(c, 2), _pow(d, 2))),
                        _add(_pow(_add(_mul(a, c), _mul(b, d)), 2),
                             _pow(_sub(_mul(a, d), _mul(b, c)), 2)),
                        "a ^ 2 * c ^ 2 + a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2 + b ^ 2 * d ^ 2"),
        }
        for name, (lhs, rhs, expected_nf) in goldens.items():
            with self.subTest(name):
                nform = ring_normal_form_pair(lhs, rhs)
                self.assertIsNotNone(nform, f"{name}: expected a normal-form pair")
                self.assertEqual(nform.normal_form, expected_nf)
        # elem_01 exact monomial/coefficient content (auditable, independent of rendering)
        nform = ring_normal_form_pair(_pow(_add(a, b), 2),
                                      _add(_add(_pow(a, 2), _mul(_mul(_i(2), a), b)), _pow(b, 2)))
        self.assertEqual(
            nform.terms,
            ((1, (("a", 2),)), (2, (("a", 1), ("b", 1))), (1, (("b", 2),))),
        )

    def test_ring_mismatch_returns_none(self) -> None:
        a, b = _v("a"), _v("b")
        self.assertIsNone(ring_normal_form_pair(_pow(_add(a, b), 2), _add(_pow(a, 2), _pow(b, 2))))

    def test_ring_guard_unsupported_expression_kinds(self) -> None:
        a, b = _v("a"), _v("b")
        unsupported = [
            BinOp("div", a, b),
            RatLit(1, 2),
            CallExpr("f", ()),
            BoolLit(True),
            LambdaExpr("x", _v("x")),
        ]
        for expr in unsupported:
            with self.subTest(kind=type(expr).__name__):
                self.assertIsNone(polynomial_of(expr))
                self.assertIsNone(ring_normal_form_pair(expr, a))
                self.assertIsNone(ring_normal_form_pair(a, expr))

    def test_ring_guard_exponent_limits(self) -> None:
        a = _v("a")
        # Exponent 32 is inside the certified limit.
        self.assertEqual(polynomial_of(_pow(a, 32)), {(("a", 32),): 1})
        # Exponent 33 exceeds the certified limit: honest unsupported, never approximated.
        self.assertIsNone(polynomial_of(_pow(a, 33)))
        # Non-literal exponent is outside the certified fragment.
        self.assertIsNone(polynomial_of(BinOp("pow", a, _v("k"))))
        # Negative exponent is outside the certified fragment.
        self.assertIsNone(polynomial_of(BinOp("pow", a, _i(-1))))

    def test_ring_guard_resource_caps(self) -> None:
        # Monomial-count cap: (x0+1)...(x7+1) has 2^8 = 256 monomials (allowed);
        # one more factor exceeds 256 and must be honestly rejected.
        def binomial_product(k: int) -> BinOp:
            expr = _add(_v("x0"), _i(1))
            for i in range(1, k):
                expr = _mul(expr, _add(_v(f"x{i}"), _i(1)))
            return expr

        poly8 = polynomial_of(binomial_product(8))
        self.assertIsNotNone(poly8)
        self.assertEqual(len(poly8), 256)
        self.assertIsNone(polynomial_of(binomial_product(9)))
        # Total-degree cap: degree 64 allowed, 65 rejected.
        self.assertIsNotNone(polynomial_of(_mul(_pow(_v("a"), 32), _pow(_v("b"), 32))))
        self.assertIsNone(
            polynomial_of(_mul(_mul(_pow(_v("a"), 32), _pow(_v("b"), 32)), _v("c")))
        )

    def test_binder_type_guard(self) -> None:
        self.assertTrue(ring_binder_types_supported([]))  # ground goals accepted
        self.assertTrue(ring_binder_types_supported([Binder("a", REAL)]))
        self.assertTrue(ring_binder_types_supported([Binder("n", INT)]))
        self.assertTrue(ring_binder_types_supported([Binder("q", RAT), Binder("z", COMPLEX)]))
        self.assertFalse(ring_binder_types_supported([Binder("n", NAT)]))
        self.assertFalse(ring_binder_types_supported([Binder("a", INT), Binder("n", NAT)]))

    def test_negative_leading_coefficient_rendering(self) -> None:
        a, b = _v("a"), _v("b")
        lhs = _sub(_pow(b, 2), _pow(a, 2))
        nform = ring_normal_form_pair(lhs, lhs)
        self.assertIsNotNone(nform)
        self.assertEqual(nform.normal_form, "(-a ^ 2) + b ^ 2")
        self.assertEqual(render_ring_lhs_claim(nform), "((b ^ 2) - (a ^ 2)) = (-a ^ 2) + b ^ 2")

    def test_parseback_fidelity_via_forward_frontend(self) -> None:
        """Rendered normal forms re-parse through the real forward frontend to the
        exact same integer polynomial (semantic parse-back fidelity)."""
        a, b = _v("a"), _v("b")
        # Negative-leading-coefficient case: (-a^2) + b^2 must parse as -(a^2) + b^2.
        nform = ring_normal_form_pair(_sub(_pow(b, 2), _pow(a, 2)), _sub(_pow(b, 2), _pow(a, 2)))
        claim = f"{nform.normal_form} = {nform.normal_form}"
        res = parse_discourse(f"Theorem r8_pb:\nGoal: {claim}.\nQED.\n")
        self.assertIsNotNone(res.theorem)
        concl = res.theorem.conclusion
        self.assertIsInstance(concl, Compare)
        expected = {(("a", 2),): -1, (("b", 2),): 1}
        self.assertEqual(polynomial_of(concl.left), expected)
        self.assertEqual(polynomial_of(concl.right), expected)
        self.assertEqual(render_polynomial(polynomial_of(concl.left)), "(-a ^ 2) + b ^ 2")
        # elem_01 shape: the fully parenthesized benchmark goal re-parses to N.
        goal = "((a + b) ^ 2) = (((a ^ 2) + ((2 * a) * b)) + (b ^ 2))"
        res2 = parse_discourse(f"Theorem r8_pb2:\nGoal: {goal}.\nQED.\n")
        self.assertIsNotNone(res2.theorem)
        concl2 = res2.theorem.conclusion
        self.assertIsInstance(concl2, Compare)
        self.assertEqual(polynomial_of(concl2.left), polynomial_of(concl2.right))
        self.assertEqual(
            render_polynomial(polynomial_of(concl2.left)), "a ^ 2 + 2 * a * b + b ^ 2"
        )


# ---------------------------------------------------------------------------
# 2. Linear difference-certificate engine
# ---------------------------------------------------------------------------


class TestDifferenceEngine(unittest.TestCase):
    def test_diff_goldens_elem_14_15(self) -> None:
        n = _v("n")
        cert14 = linear_difference_certificate(
            Compare("lt", n, _add(n, _i(1))), [Binder("n", INT)]
        )
        self.assertIsNotNone(cert14)
        self.assertEqual(cert14.difference, 1)
        self.assertEqual(cert14.relation, "lt")
        self.assertEqual(cert14.lhs, "n")
        self.assertEqual(cert14.rhs, "(n + 1)")
        self.assertEqual(render_difference_claim(cert14), "((n + 1) - n) = 1")
        cert15 = linear_difference_certificate(
            Compare("ne", _add(_mul(_i(2), n), _i(1)), _mul(_i(2), n)), [Binder("n", INT)]
        )
        self.assertIsNotNone(cert15)
        self.assertEqual(cert15.difference, -1)
        self.assertEqual(cert15.relation, "ne")
        self.assertEqual(render_difference_claim(cert15), "((2 * n) - ((2 * n) + 1)) = -1")

    def test_diff_orientation_table(self) -> None:
        n = _v("n")
        # rhs - lhs = k for rhs = n + k; check each relation's orientation.
        table = {
            "lt": ([1, 5], [-1, -3, 0]),   # need c > 0
            "le": ([0, 1, 5], [-1]),       # need c >= 0
            "gt": ([-1, -5], [0, 1]),      # need c < 0
            "ge": ([-1, 0], [1]),          # need c <= 0
            "eq": ([0], [1, -1]),          # need c == 0
            "ne": ([1, -1], [0]),          # need c != 0
        }
        for rel, (valid, invalid) in table.items():
            for k in valid:
                with self.subTest(rel=rel, k=k, expect="cert"):
                    cert = linear_difference_certificate(
                        Compare(rel, n, _add(n, _i(k))), [Binder("n", INT)]
                    )
                    self.assertIsNotNone(cert)
                    self.assertEqual(cert.difference, k)
            for k in invalid:
                with self.subTest(rel=rel, k=k, expect="none"):
                    self.assertIsNone(
                        linear_difference_certificate(
                            Compare(rel, n, _add(n, _i(k))), [Binder("n", INT)]
                        )
                    )

    def test_diff_nonconstant_difference_returns_none(self) -> None:
        n = _v("n")
        # 2n + 1 != 4n has difference 2n - 1: non-constant => honestly uncertified.
        self.assertIsNone(
            linear_difference_certificate(
                Compare("ne", _add(_mul(_i(2), n), _i(1)), _mul(_i(4), n)),
                [Binder("n", INT)],
            )
        )
        # 2n < 3n has difference n: true for n > 0 but not a constant difference;
        # the certificate is sound but incomplete by design.
        self.assertIsNone(
            linear_difference_certificate(
                Compare("lt", _mul(_i(2), n), _mul(_i(3), n)), [Binder("n", INT)]
            )
        )

    def test_diff_binder_guards(self) -> None:
        n = _v("n")
        concl = Compare("lt", n, _add(n, _i(1)))
        self.assertIsNone(linear_difference_certificate(concl, []))  # ground excluded
        self.assertIsNone(linear_difference_certificate(concl, [Binder("n", NAT)]))
        self.assertIsNone(linear_difference_certificate(concl, [Binder("r", REAL)]))
        self.assertIsNone(
            linear_difference_certificate(concl, [Binder("n", INT), Binder("r", REAL)])
        )


# ---------------------------------------------------------------------------
# 3. Statement-driven decoder helper
# ---------------------------------------------------------------------------


class TestStatementCertificateHelper(unittest.TestCase):
    def test_helper_ring_chain_steps(self) -> None:
        a, b = _v("a"), _v("b")
        concl = Compare(
            "eq", _pow(_add(a, b), 2),
            _add(_add(_pow(a, 2), _mul(_mul(_i(2), a), b)), _pow(b, 2)),
        )
        decoded = DecodedStatement(
            "r8_helper_ring", binders=[Binder("a", REAL), Binder("b", REAL)], conclusion=concl
        )
        steps = reconstruct_statement_certificate(decoded)
        self.assertIsNotNone(steps)
        self.assertEqual([s.step_id for s in steps], ["c_ring_lhs", "c_ring_rhs", "c_ring_final"])
        self.assertTrue(all(s.kind == ReconstructionKind.CERTIFIED_ALTERNATIVE_DERIVATION for s in steps))
        self.assertEqual(steps[0].claim, "((a + b) ^ 2) = a ^ 2 + 2 * a * b + b ^ 2")
        self.assertEqual(
            steps[1].claim, "(((a ^ 2) + ((2 * a) * b)) + (b ^ 2)) = a ^ 2 + 2 * a * b + b ^ 2"
        )
        self.assertEqual(steps[2].claim, format_prop(concl))
        self.assertEqual(steps[2].cited_theorems, ["Morph.Arithmetic.normal_form_chain_sound"])
        self.assertIsNotNone(steps[0].normal_form_data)
        self.assertEqual(steps[1].normal_form_data, steps[0].normal_form_data)
        self.assertEqual(steps[2].normal_form_data, steps[0].normal_form_data)
        self.assertTrue(all(not s.is_classical and not s.is_computational for s in steps))

    def test_helper_omega_chain_steps(self) -> None:
        n = _v("n")
        concl = Compare("lt", n, _add(n, _i(1)))
        decoded = DecodedStatement("r8_helper_omega", binders=[Binder("n", INT)], conclusion=concl)
        steps = reconstruct_statement_certificate(decoded)
        self.assertIsNotNone(steps)
        self.assertEqual([s.step_id for s in steps], ["c_omega_diff", "c_omega_final"])
        self.assertTrue(all(s.kind == ReconstructionKind.CERTIFIED_ALTERNATIVE_DERIVATION for s in steps))
        self.assertEqual(steps[0].claim, "((n + 1) - n) = 1")
        self.assertEqual(steps[1].claim, format_prop(concl))
        self.assertEqual(steps[1].cited_theorems, ["Morph.Arithmetic.difference_certificate_lt"])
        self.assertIsNotNone(steps[0].difference_data)
        self.assertEqual(steps[1].difference_data, steps[0].difference_data)

    def test_helper_rejects_hypotheses_and_unsupported(self) -> None:
        a, b, n = _v("a"), _v("b"), _v("n")
        # Hypotheses present: statement-driven path must not fire (family paths own it).
        decoded_h = DecodedStatement(
            "r8_h",
            binders=[Binder("a", INT), Binder("b", INT)],
            assumptions=[Assumption("h", Compare("le", a, b))],
            conclusion=Compare("lt", a, _add(a, _i(1))),
        )
        self.assertIsNone(reconstruct_statement_certificate(decoded_h))
        # Division is outside the integer-polynomial fragment.
        decoded_div = DecodedStatement(
            "r8_d",
            binders=[Binder("a", REAL), Binder("b", REAL)],
            conclusion=Compare("eq", BinOp("div", a, b), _mul(a, BinOp("div", _i(1), b))),
        )
        self.assertIsNone(reconstruct_statement_certificate(decoded_div))
        # Nat binders: ring path binder guard and omega path Int guard both hold.
        decoded_nat = DecodedStatement(
            "r8_n",
            binders=[Binder("n", NAT)],
            conclusion=Compare("eq", _pow(_add(n, _i(1)), 2), _add(_add(_pow(n, 2), _mul(_mul(_i(2), n), _i(1))), _i(1))),
        )
        self.assertIsNone(reconstruct_statement_certificate(decoded_nat))
        # Orientation failure: n + 1 < n has difference -1, orientation of `lt` fails.
        decoded_orient = DecodedStatement(
            "r8_o",
            binders=[Binder("n", INT)],
            conclusion=Compare("lt", _add(n, _i(1)), n),
        )
        self.assertIsNone(reconstruct_statement_certificate(decoded_orient))
        # No conclusion at all.
        decoded_none = DecodedStatement("r8_x", binders=[Binder("n", INT)])
        self.assertIsNone(reconstruct_statement_certificate(decoded_none))


# ---------------------------------------------------------------------------
# 4. Discourse-generator integrity gates
# ---------------------------------------------------------------------------


def _ring_decoded() -> DecodedStatement:
    a, b = _v("a"), _v("b")
    concl = Compare(
        "eq", _pow(_add(a, b), 2),
        _add(_add(_pow(a, 2), _mul(_mul(_i(2), a), b)), _pow(b, 2)),
    )
    return DecodedStatement(
        "r8_gate_ring", binders=[Binder("a", REAL), Binder("b", REAL)], conclusion=concl
    )


def _omega_decoded() -> DecodedStatement:
    n = _v("n")
    concl = Compare("lt", n, _add(n, _i(1)))
    return DecodedStatement("r8_gate_omega", binders=[Binder("n", INT)], conclusion=concl)


class TestDiscourseChainGates(unittest.TestCase):
    def test_ring_chain_emitted_when_consistent(self) -> None:
        decoded = _ring_decoded()
        steps = reconstruct_statement_certificate(decoded)
        deriv = ScopedDerivation(theorem_name=decoded.theorem_name, steps=[_deriv_step(s) for s in steps])
        gen = generate_discourse_from_derivation(decoded, deriv)
        self.assertIn("Have h_nf_lhs: ((a + b) ^ 2) = a ^ 2 + 2 * a * b + b ^ 2.", gen.controlled_discourse)
        self.assertIn(
            "Have h_nf_rhs: (((a ^ 2) + ((2 * a) * b)) + (b ^ 2)) = a ^ 2 + 2 * a * b + b ^ 2.",
            gen.controlled_discourse,
        )
        self.assertIn(
            "Since h_nf_lhs, h_nf_rhs, h_final: ((a + b) ^ 2) = (((a ^ 2) + ((2 * a) * b)) + (b ^ 2)).",
            gen.controlled_discourse,
        )
        self.assertTrue(gen.justification_complete)
        self.assertEqual(gen.discourse_notes, [])

    def test_ring_chain_corruption_gates(self) -> None:
        for corruption in ("lhs_statement", "rhs_data_missing", "final_statement", "all_data_missing"):
            with self.subTest(corruption):
                decoded = _ring_decoded()
                steps = [
                    _deriv_step(s) for s in reconstruct_statement_certificate(decoded)
                ]
                by_id = {s.step_id: s for s in steps}
                if corruption == "lhs_statement":
                    by_id["c_ring_lhs"].statement = "corrupted"
                elif corruption == "rhs_data_missing":
                    by_id["c_ring_rhs"].normal_form_data = None
                elif corruption == "final_statement":
                    by_id["c_ring_final"].statement = "x = y"
                else:
                    for s in steps:
                        s.normal_form_data = None
                deriv = ScopedDerivation(theorem_name=decoded.theorem_name, steps=steps)
                gen = generate_discourse_from_derivation(decoded, deriv)
                self.assertNotIn("h_nf_lhs", gen.controlled_discourse)
                self.assertNotIn("h_nf_rhs", gen.controlled_discourse)
                self.assertFalse(gen.justification_complete)
                self.assertTrue(gen.discourse_notes)

    def test_omega_chain_emitted_and_corruption_gates(self) -> None:
        decoded = _omega_decoded()
        steps = [_deriv_step(s) for s in reconstruct_statement_certificate(decoded)]
        deriv = ScopedDerivation(theorem_name=decoded.theorem_name, steps=steps)
        gen = generate_discourse_from_derivation(decoded, deriv)
        self.assertIn("Have h_diff: ((n + 1) - n) = 1.", gen.controlled_discourse)
        self.assertIn("Since h_diff, h_final: n < (n + 1).", gen.controlled_discourse)
        self.assertTrue(gen.justification_complete)
        self.assertEqual(gen.discourse_notes, [])

        for corruption in ("data_missing", "statement", "data_mismatch"):
            with self.subTest(corruption):
                steps2 = [_deriv_step(s) for s in reconstruct_statement_certificate(_omega_decoded())]
                by_id = {s.step_id: s for s in steps2}
                if corruption == "data_missing":
                    by_id["c_omega_diff"].difference_data = None
                elif corruption == "statement":
                    by_id["c_omega_diff"].statement = "corrupted"
                else:
                    by_id["c_omega_final"].difference_data = DifferenceCertificate(
                        lhs="n", rhs="(n + 2)", relation="lt", difference=2
                    )
                deriv2 = ScopedDerivation(theorem_name="r8_gate_omega", steps=steps2)
                gen2 = generate_discourse_from_derivation(_omega_decoded(), deriv2)
                self.assertNotIn("h_diff", gen2.controlled_discourse)
                self.assertFalse(gen2.justification_complete)
                self.assertTrue(gen2.discourse_notes)


# ---------------------------------------------------------------------------
# 5. Kernel round trips (real Lean 4 + local Mathlib workspace)
# ---------------------------------------------------------------------------


@unittest.skipUnless(_MATHLIB_READY, "prebuilt local Mathlib workspace unavailable")
class TestRound8CertificateRoundtrip(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.rev = MorphReverseCompiler(REPO_ROOT, profile="lean-mathlib")
        cls.tmpdir = tempfile.TemporaryDirectory()
        cls.lean_path = Path(cls.tmpdir.name) / "r8_certificate.lean"
        cls.lean_path.write_text(RT_SNIPPET, encoding="utf-8")
        cls.results = {
            r.extracted.name: r
            for r in cls.rev.decompile_lean_file(
                cls.lean_path, level="exposition", roundtrip=True
            )
        }

    @classmethod
    def tearDownClass(cls) -> None:
        cls.tmpdir.cleanup()

    def _assert_complete_chain(self, name: str, expected_lines: list[str]) -> None:
        r = self.results[name]
        d = r.discourse
        for line in expected_lines:
            self.assertIn(line, d.controlled_discourse, f"{name}: missing {line!r}")
        self.assertTrue(d.justification_complete, f"{name}: not justified")
        self.assertEqual(d.discourse_notes, [], f"{name}: unexpected notes")
        self.assertEqual(r.trust.unresolved_obligations, [], f"{name}: unresolved obligations")
        self.assertTrue(r.trust.round_trip_verified, f"{name}: roundtrip={r.roundtrip_status}")
        self.assertTrue(r.trust.derivation_certified, f"{name}: derivation not certified")
        self.assertEqual(r.trust.highest_status().value, "ROUND_TRIP_VERIFIED")
        # Grammar parity: the emitted discourse re-parses through the forward
        # discourse frontend without errors (round-trip already kernel-proved it).
        parsed = parse_discourse(d.controlled_discourse)
        errors = [dg for dg in parsed.diagnostics if dg.severity.name == "ERROR"]
        self.assertEqual(errors, [], f"{name}: forward re-parse errors: {errors}")

    def test_elem_01_ring_chain_roundtrip(self) -> None:
        self._assert_complete_chain(
            "r8_rt_sq_sum",
            [
                "Have h_nf_lhs: ((a + b) ^ 2) = a ^ 2 + 2 * a * b + b ^ 2.",
                "Have h_nf_rhs: (((a ^ 2) + ((2 * a) * b)) + (b ^ 2)) = a ^ 2 + 2 * a * b + b ^ 2.",
                "Since h_nf_lhs, h_nf_rhs, h_final: ((a + b) ^ 2) = (((a ^ 2) + ((2 * a) * b)) + (b ^ 2)).",
            ],
        )
        r = self.results["r8_rt_sq_sum"]
        cert_steps = [s for s in r.derivation.all_steps_flat() if s.rule == "certificate"]
        self.assertEqual([s.step_id for s in cert_steps], ["c_ring_lhs", "c_ring_rhs", "c_ring_final"])
        self.assertTrue(
            all(s.kind == ReconstructionKind.CERTIFIED_ALTERNATIVE_DERIVATION for s in cert_steps)
        )
        self.assertIn(
            "Morph.Arithmetic.normal_form_chain_sound", r.derivation.cited_theorems
        )

    def test_elem_14_omega_chain_roundtrip(self) -> None:
        self._assert_complete_chain(
            "r8_rt_succ_lt",
            [
                "Have h_diff: ((n + 1) - n) = 1.",
                "Since h_diff, h_final: n < (n + 1).",
            ],
        )
        r = self.results["r8_rt_succ_lt"]
        cert_steps = [s for s in r.derivation.all_steps_flat() if s.rule == "certificate"]
        self.assertEqual([s.step_id for s in cert_steps], ["c_omega_diff", "c_omega_final"])
        self.assertTrue(
            all(s.kind == ReconstructionKind.CERTIFIED_ALTERNATIVE_DERIVATION for s in cert_steps)
        )
        self.assertIn(
            "Morph.Arithmetic.difference_certificate_lt", r.derivation.cited_theorems
        )

    def test_elem_15_ne_chain_roundtrip(self) -> None:
        self._assert_complete_chain(
            "r8_rt_odd_ne",
            [
                "Have h_diff: ((2 * n) - ((2 * n) + 1)) = -1.",
                "Since h_diff, h_final: ((2 * n) + 1) != (2 * n).",
            ],
        )
        r = self.results["r8_rt_odd_ne"]
        self.assertIn(
            "Morph.Arithmetic.difference_certificate_ne", r.derivation.cited_theorems
        )

    def test_hypothesis_target_untouched(self) -> None:
        """omega with hypotheses keeps its Round 6 behavior: no statement-driven
        chain (the helper requires hypothesis-free goals), still fully justified
        via the dependency-declared `Since h1, h2, h_final` path."""
        r = self.results["r8_rt_trans"]
        ids = [s.step_id for s in r.derivation.all_steps_flat()]
        self.assertFalse(any(i.startswith("c_omega_") or i.startswith("c_ring_") for i in ids),
                         f"statement-driven chain leaked into a hypothesis-bearing goal: {ids}")
        self.assertTrue(r.discourse.justification_complete)
        self.assertEqual(r.discourse.discourse_notes, [])
        self.assertTrue(r.trust.round_trip_verified, f"roundtrip={r.roundtrip_status}")
        self.assertEqual(r.trust.highest_status().value, "ROUND_TRIP_VERIFIED")

    def test_nat_binder_gets_no_chain(self) -> None:
        """Nat binders are outside the certified integer-polynomial fragment
        (truncated subtraction): no statement-driven chain may be fabricated."""
        r = self.results["r8_rt_nat_succ_le"]
        ids = [s.step_id for s in r.derivation.all_steps_flat()]
        self.assertFalse(any(i.startswith("c_omega_") or i.startswith("c_ring_") for i in ids),
                         f"fabricated chain for a Nat goal: {ids}")
        # Honest fallback: incomplete with an explicit derivation note.
        self.assertFalse(r.discourse.justification_complete)
        self.assertTrue(r.discourse.discourse_notes)


if __name__ == "__main__":
    unittest.main()
