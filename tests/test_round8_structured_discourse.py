"""Round 8 Structured-Discourse Test Suite (M2, OB-R6-02 closure).

Tests:
1. Capture-avoiding named substitution (`src/morph/semantics/substitution.py`):
   motive-instance computation, quantifier/lambda capture avoidance, shadowed
   binders, the `SubstitutionUnsupported` type guard, and word-boundary scans.
2. Genuine `Nat.rec` induction decoding (`_decode_induction_certificate`):
   rec/recOn shapes, motive-is-goal gate, fresh-name resolution under
   collision, opaque-motive and shape rejections (never fabricated branches).
3. Discourse-generator integrity gates: the `By induction on` chain is emitted
   only for a consistent, motive-is-goal certificate; corrupted motive data or
   a refused motive falls through to the honest note path.
4. Compression propagation: `induction_data` survives `_compress_scope`.
5. Kernel round trips (`lean-core` profile, real Lean 4): struct_06/struct_07
   induction and struct_04 case split are complete, justified, and round-trip
   verified; struct_05 (conjunction of cross-theorem subproofs) keeps the
   honest disclosure note.
"""

from __future__ import annotations

import copy
import re
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path

from src.morph.ast_nodes import (
    BinOp,
    Binder,
    Compare,
    Expr,
    IntLit,
    LambdaExpr,
    PropLit,
    PropVar,
    Quantifier,
    Var,
)
from src.morph.exposition.proof_compression import compress_derivation
from src.morph.frontends.discourse_frontend import parse_discourse
from src.morph.linguistics.discourse_generation import generate_discourse_from_derivation
from src.morph.reverse.expression_decoder import DecodedStatement
from src.morph.reverse.lean_environment import ExtractedDeclaration
from src.morph.reverse.proof_term_decoder import (
    DerivStep,
    InductionCertificate,
    ProofTermDecompiler,
    ScopedDerivation,
)
from src.morph.reverse.reverse_pipeline import MorphReverseCompiler
from src.morph.reverse.status import ReconstructionKind
from src.morph.semantics.substitution import (
    SubstitutionUnsupported,
    free_vars_expr,
    free_vars_prop,
    subst_expr,
    subst_prop,
    type_mentions_name,
)
from src.morph.types import INT, NAT, ZModType

REPO_ROOT = Path(__file__).resolve().parent.parent

BENCH_SRC = (REPO_ROOT / "benchmarks" / "round5_benchmark.py").read_text(encoding="utf-8")
TIER_D_LEAN = re.search(r'TIER_D_LEAN = r"""(.*?)"""', BENCH_SRC, re.S).group(1)


def _v(name: str) -> Var:
    return Var(name)


def _i(k: int) -> IntLit:
    return IntLit(k)


def _add(l: Expr, r: Expr) -> BinOp:
    return BinOp("add", l, r)


# ---------------------------------------------------------------------------
# 1. Capture-avoiding named substitution
# ---------------------------------------------------------------------------


class TestSubstitution(unittest.TestCase):
    def test_motive_instances(self) -> None:
        motive = Compare("eq", _add(_v("x"), _i(0)), _v("x"))
        base = subst_prop(motive, "x", _i(0))
        self.assertEqual(base, Compare("eq", _add(_i(0), _i(0)), _i(0)))
        ih = subst_prop(motive, "x", _v("k"))
        self.assertEqual(ih, Compare("eq", _add(_v("k"), _i(0)), _v("k")))
        step = subst_prop(motive, "x", _add(_v("k"), _i(1)))
        self.assertEqual(
            step,
            Compare("eq", _add(_add(_v("k"), _i(1)), _i(0)), _add(_v("k"), _i(1))),
        )

    def test_quantifier_capture_avoidance(self) -> None:
        # (forall k, x = k)[x := k] must rename the bound k, never capture.
        q = Quantifier("forall", "k", NAT, Compare("eq", _v("x"), _v("k")))
        r = subst_prop(q, "x", _v("k"))
        self.assertNotEqual(r.var, "k")
        self.assertEqual(free_vars_prop(r), {"k"})
        self.assertEqual(r.body, Compare("eq", _v("k"), _v(r.var)))

    def test_shadowed_binder_untouched(self) -> None:
        s = Quantifier("forall", "x", NAT, Compare("eq", _v("x"), _i(0)))
        self.assertEqual(subst_prop(s, "x", _i(1)), s)

    def test_lambda_capture_avoidance(self) -> None:
        lam = LambdaExpr("y", _add(_v("x"), _v("y")))
        r = subst_expr(lam, "x", _v("y"))
        self.assertNotEqual(r.var, "y")
        self.assertEqual(r.body, _add(_v("y"), _v(r.var)))

    def test_type_mention_guard(self) -> None:
        q = Quantifier("forall", "y", ZModType("x"), PropLit(True))
        with self.assertRaises(SubstitutionUnsupported):
            subst_prop(q, "x", _i(0))
        # Word-boundary scan: substituting a non-word fragment must not fire.
        q2 = Quantifier("forall", "y", ZModType("5"), PropLit(True))
        self.assertEqual(subst_prop(q2, "mo", _i(0)), q2)
        self.assertTrue(type_mentions_name(ZModType("x"), "x"))
        self.assertFalse(type_mentions_name(ZModType("Nat"), "at"))

    def test_free_vars(self) -> None:
        self.assertEqual(free_vars_expr(_add(_v("a"), _v("b"))), {"a", "b"})
        self.assertEqual(free_vars_expr(LambdaExpr("a", _add(_v("a"), _v("b")))), {"b"})
        self.assertEqual(free_vars_prop(Quantifier("forall", "a", NAT, PropLit(True))), set())


# ---------------------------------------------------------------------------
# 2. Genuine Nat.rec induction decoding
# ---------------------------------------------------------------------------


def _nat_const() -> dict:
    return {"k": "const", "n": "Nat"}


def _zero() -> dict:
    return {"k": "const", "n": "Nat.zero"}


def _bvar(i: int) -> dict:
    return {"k": "bvar", "i": i}


def _of_nat_zero() -> dict:
    return {
        "k": "app",
        "fn": {"k": "const", "n": "OfNat.ofNat"},
        "args": [
            _nat_const(),
            {"k": "nat", "v": 0},
            {
                "k": "app",
                "fn": {"k": "const", "n": "instOfNatNat"},
                "args": [{"k": "nat", "v": 0}],
            },
        ],
    }


def _hadd(a: dict, b: dict) -> dict:
    return {
        "k": "app",
        "fn": {"k": "const", "n": "HAdd.hAdd"},
        "args": [
            _nat_const(),
            _nat_const(),
            _nat_const(),
            {
                "k": "app",
                "fn": {"k": "const", "n": "instHAdd"},
                "args": [_nat_const(), {"k": "const", "n": "instAddNat"}],
            },
            a,
            b,
        ],
    }


def _eq_nat(lhs: dict, rhs: dict) -> dict:
    return {"k": "app", "fn": {"k": "const", "n": "Eq"}, "args": [_nat_const(), lhs, rhs]}


def _motive_body() -> dict:
    # `fun x => x + 0 = x`
    return _eq_nat(_hadd(_bvar(0), _of_nat_zero()), _bvar(0))


def _lam(name: str, dom: dict, body: dict) -> dict:
    return {"k": "lam", "n": name, "bi": "default", "dom": dom, "body": body}


def _synthetic_rec_args() -> list[dict]:
    """The four `Nat.rec` arguments: motive, base, step, target."""
    motive = _lam("x._motive", _nat_const(), _motive_body())
    base = {"k": "app", "fn": {"k": "const", "n": "rfl"}, "args": [_nat_const(), _hadd(_zero(), _of_nat_zero())]}
    step = _lam(
        "k",
        _nat_const(),
        _lam(
            "ih",
            _eq_nat(_hadd(_bvar(1), _of_nat_zero()), _bvar(1)),
            {
                "k": "app",
                "fn": {"k": "const", "n": "congrArg"},
                "args": [_nat_const(), _nat_const(), _bvar(1), _bvar(1), {"k": "const", "n": "Nat.succ"}, _bvar(0)],
            },
        ),
    )
    return [motive, base, step, _bvar(0)]


def _synthetic_rec_term() -> dict:
    """`fun n => Nat.rec (fun x => x + 0 = x) rfl (fun k ih => congrArg Nat.succ ih) n`."""
    inner = {
        "k": "app",
        "fn": {"k": "const", "n": "Nat.rec"},
        "args": _synthetic_rec_args(),
    }
    return _lam("n", _nat_const(), inner)


def _synthetic_decoded(conclusion: Compare | None = None) -> DecodedStatement:
    n = _v("n")
    return DecodedStatement(
        "r8_syn_ind",
        binders=[Binder("n", NAT)],
        conclusion=(
            conclusion
            if conclusion is not None
            else Compare("eq", _add(n, _i(0)), n)
        ),
    )


def _synthetic_decompiler(decoded: DecodedStatement | None = None) -> ProofTermDecompiler:
    decoded = decoded or _synthetic_decoded()
    extracted = ExtractedDeclaration(
        name=decoded.theorem_name,
        kind="theorem",
        type_expr={"k": "const", "n": "Nat"},
        type_pp="(n : Nat) : n + 0 = n",
        has_value=True,
        value_expr=_synthetic_rec_term(),
        clean_axioms=True,
    )
    return ProofTermDecompiler(extracted, decoded)


class TestInductionCertificateDecode(unittest.TestCase):
    def test_valid_rec_shape(self) -> None:
        dec = _synthetic_decompiler()
        out = dec._decode_induction_certificate("Nat.rec", _synthetic_rec_args(), ["n"])
        self.assertIsNotNone(out)
        cert, base_node, step_node = out
        self.assertEqual(cert.induction_var, "n")
        self.assertEqual(cert.ind_name, "k")
        self.assertEqual(cert.ih_name, "ih")
        self.assertTrue(cert.motive_is_goal)
        self.assertEqual(cert.base_prop, Compare("eq", _add(_i(0), _i(0)), _i(0)))
        self.assertEqual(cert.ih_prop, Compare("eq", _add(_v("k"), _i(0)), _v("k")))
        self.assertEqual(
            cert.step_prop,
            Compare("eq", _add(_add(_v("k"), _i(1)), _i(0)), _add(_v("k"), _i(1))),
        )
        self.assertIsNotNone(base_node)
        self.assertIsNotNone(step_node)

    def test_recon_on_shape_target_first(self) -> None:
        args = _synthetic_rec_args()
        reordered = [args[3], args[0], args[1], args[2]]  # target first
        dec = _synthetic_decompiler()
        out = dec._decode_induction_certificate("Nat.recOn", reordered, ["n"])
        self.assertIsNotNone(out)
        self.assertEqual(out[0].induction_var, "n")
        self.assertTrue(out[0].motive_is_goal)

    def test_wrong_arity_rejected(self) -> None:
        args = _synthetic_rec_args()
        dec = _synthetic_decompiler()
        self.assertIsNone(dec._decode_induction_certificate("Nat.rec", args[:3], ["n"]))
        self.assertIsNone(dec._decode_induction_certificate("Nat.rec", args + [_bvar(0)], ["n"]))

    def test_non_bvar_target_rejected(self) -> None:
        args = _synthetic_rec_args()
        args[3] = _zero()
        dec = _synthetic_decompiler()
        self.assertIsNone(dec._decode_induction_certificate("Nat.rec", args, ["n"]))

    def test_non_lambda_motive_rejected(self) -> None:
        args = _synthetic_rec_args()
        args[0] = _nat_const()
        dec = _synthetic_decompiler()
        self.assertIsNone(dec._decode_induction_certificate("Nat.rec", args, ["n"]))

    def test_motive_goal_gate_false_on_mismatch(self) -> None:
        # Conclusion `(n + 0) = n` vs a motive instance that differs syntactically.
        decoded = _synthetic_decoded(Compare("eq", _v("n"), _add(_v("n"), _i(0))))
        dec = _synthetic_decompiler(decoded)
        out = dec._decode_induction_certificate("Nat.rec", _synthetic_rec_args(), ["n"])
        self.assertIsNotNone(out)
        self.assertFalse(out[0].motive_is_goal)

    def test_fresh_names_under_collision(self) -> None:
        # Ambient context already uses `k` and `ih`: the certificate must pick
        # fresh successor/IH names, never shadow or capture.
        decoded = DecodedStatement(
            "r8_syn_ind2",
            binders=[Binder("k", NAT), Binder("ih", INT)],
            conclusion=Compare("eq", _add(_v("ih"), _i(0)), _v("ih")),
        )
        dec = _synthetic_decompiler(decoded)
        # Target bvar 0 resolves to the innermost binder `ih` under ctx order.
        out = dec._decode_induction_certificate(
            "Nat.rec", _synthetic_rec_args(), ["ih", "k"]
        )
        self.assertIsNotNone(out)
        cert = out[0]
        self.assertEqual(cert.induction_var, "ih")
        self.assertNotIn(cert.ind_name, {"k", "ih"})
        self.assertNotIn(cert.ih_name, {"k", "ih"})
        self.assertNotIn(cert.ind_name, {"ih", "k"})

    def test_opaque_motive_rejected(self) -> None:
        args = _synthetic_rec_args()
        args[0] = _lam("x", _nat_const(), {"k": "const", "n": "SomeOpaquePred"})
        dec = _synthetic_decompiler()
        self.assertIsNone(dec._decode_induction_certificate("Nat.rec", args, ["n"]))

    def test_decompile_end_to_end_synthetic(self) -> None:
        dec = _synthetic_decompiler()
        deriv = dec.decompile()
        ind_steps = [s for s in deriv.steps if s.rule == "induction"]
        self.assertEqual(len(ind_steps), 1)
        st = ind_steps[0]
        self.assertIsNotNone(st.induction_data)
        self.assertTrue(st.induction_data.motive_is_goal)
        self.assertEqual(len(st.branches), 2)
        self.assertTrue(st.branches[0], "base branch must carry the decoded rfl step")
        self.assertTrue(st.branches[1], "step branch must carry the decoded congrArg step")


# ---------------------------------------------------------------------------
# 3. Discourse-generator integrity gates
# ---------------------------------------------------------------------------


def _induction_step(cert: InductionCertificate | None, *, kind=ReconstructionKind.EXACT_TRACE_RECONSTRUCTION) -> DerivStep:
    return DerivStep(
        step_id="ind1",
        rule="induction",
        kind=kind,
        scope_id=0,
        statement="Proof by structural induction on `n`",
        justification="test",
        branches=[[], []],
        branch_labels=["Base case (0)", "Inductive step (k + 1)"],
        induction_data=cert,
    )


def _induction_decoded() -> DecodedStatement:
    n = _v("n")
    return DecodedStatement(
        "r8_gate_ind", binders=[Binder("n", NAT)], conclusion=Compare("eq", _add(n, _i(0)), n)
    )


def _good_cert() -> InductionCertificate:
    motive = Compare("eq", _add(_v("m_motive"), _i(0)), _v("m_motive"))
    return InductionCertificate(
        induction_var="n",
        base_prop=Compare("eq", _add(_i(0), _i(0)), _i(0)),
        ih_prop=Compare("eq", _add(_v("k"), _i(0)), _v("k")),
        step_prop=Compare("eq", _add(_add(_v("k"), _i(1)), _i(0)), _add(_v("k"), _i(1))),
        motive_is_goal=True,
    )


class TestInductionDiscourseGates(unittest.TestCase):
    def test_chain_emitted_when_consistent(self) -> None:
        decoded = _induction_decoded()
        deriv = ScopedDerivation(
            theorem_name=decoded.theorem_name, steps=[_induction_step(_good_cert())]
        )
        gen = generate_discourse_from_derivation(decoded, deriv)
        self.assertIn("By induction on n:", gen.controlled_discourse)
        self.assertIn("Base case: (0 + 0) = 0.", gen.controlled_discourse)
        self.assertIn("Inductive step (k, ih): ((k + 1) + 0) = (k + 1).", gen.controlled_discourse)
        self.assertTrue(gen.justification_complete)
        self.assertEqual(gen.discourse_notes, [])
        # Forward-frontend parity: the emitted chain re-parses without errors.
        parsed = parse_discourse(gen.controlled_discourse)
        errors = [dg for dg in parsed.diagnostics if dg.severity.name == "ERROR"]
        self.assertEqual(errors, [])

    def test_corrupted_motive_data_gates(self) -> None:
        good = _good_cert()
        corruptions = {
            # ih inconsistent with step: substituting k := k+1 gives the wrong prop
            "ih_corrupted": replace(good, ih_prop=Compare("eq", _add(_v("k"), _i(1)), _v("k"))),
            # ih inconsistent with base
            "base_corrupted": replace(good, base_prop=Compare("eq", _add(_i(1), _i(0)), _i(0))),
            # step corrupted independently
            "step_corrupted": replace(good, step_prop=Compare("eq", _add(_v("k"), _i(1)), _v("k"))),
            # motive gate refused
            "motive_not_goal": replace(good, motive_is_goal=False),
        }
        decoded = _induction_decoded()
        for label, cert in corruptions.items():
            with self.subTest(label):
                deriv = ScopedDerivation(
                    theorem_name=decoded.theorem_name, steps=[_induction_step(cert)]
                )
                gen = generate_discourse_from_derivation(decoded, deriv)
                self.assertNotIn("By induction on", gen.controlled_discourse)
                self.assertFalse(gen.justification_complete)
                self.assertTrue(gen.discourse_notes)

    def test_missing_certificate_gates(self) -> None:
        decoded = _induction_decoded()
        deriv = ScopedDerivation(
            theorem_name=decoded.theorem_name, steps=[_induction_step(None, kind=ReconstructionKind.PARTIAL_EXPLANATION)]
        )
        gen = generate_discourse_from_derivation(decoded, deriv)
        self.assertNotIn("By induction on", gen.controlled_discourse)
        self.assertFalse(gen.justification_complete)

    def test_custom_names_emitted(self) -> None:
        cert = InductionCertificate(
            induction_var="n",
            base_prop=Compare("eq", _add(_i(0), _i(0)), _i(0)),
            ih_prop=Compare("eq", _add(_v("kk"), _i(0)), _v("kk")),
            step_prop=Compare("eq", _add(_add(_v("kk"), _i(1)), _i(0)), _add(_v("kk"), _i(1))),
            ind_name="kk",
            ih_name="ihh",
            motive_is_goal=True,
        )
        decoded = _induction_decoded()
        deriv = ScopedDerivation(theorem_name=decoded.theorem_name, steps=[_induction_step(cert)])
        gen = generate_discourse_from_derivation(decoded, deriv)
        self.assertIn("Inductive step (kk, ihh): ((kk + 1) + 0) = (kk + 1).", gen.controlled_discourse)
        parsed = parse_discourse(gen.controlled_discourse)
        errors = [dg for dg in parsed.diagnostics if dg.severity.name == "ERROR"]
        self.assertEqual(errors, [])


# ---------------------------------------------------------------------------
# 4. Compression propagation
# ---------------------------------------------------------------------------


class TestCompressionPropagation(unittest.TestCase):
    def test_induction_data_survives_compression(self) -> None:
        decoded = _induction_decoded()
        cert = _good_cert()
        deriv = ScopedDerivation(
            theorem_name=decoded.theorem_name,
            steps=[
                DerivStep(
                    step_id="intro1",
                    rule="intro_var",
                    kind=ReconstructionKind.EXACT_TRACE_RECONSTRUCTION,
                    scope_id=0,
                    statement="Fix n : Nat",
                    justification="test",
                ),
                _induction_step(cert),
            ],
        )
        comp = compress_derivation(deriv)
        ind = [s for s in comp.compressed.steps if s.rule == "induction"]
        self.assertEqual(len(ind), 1)
        self.assertIsNotNone(ind[0].induction_data)
        self.assertEqual(ind[0].induction_data, cert)


# ---------------------------------------------------------------------------
# 5. Kernel round trips (real Lean 4, lean-core profile)
# ---------------------------------------------------------------------------


class TestStructuredRoundtrip(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.rev = MorphReverseCompiler(REPO_ROOT, profile="lean-core")
        cls.tmpdir = tempfile.TemporaryDirectory()
        cls.lean_path = Path(cls.tmpdir.name) / "r8_structured.lean"
        cls.lean_path.write_text(TIER_D_LEAN.lstrip("\n"), encoding="utf-8")
        cls.results = {
            r.extracted.name: r
            for r in cls.rev.decompile_lean_file(
                cls.lean_path,
                theorem_names=[
                    "struct_04_case_sign",
                    "struct_05_nested_cases",
                    "struct_06_ind_add_zero",
                    "struct_07_ind_zero_add",
                ],
                level="exposition",
                roundtrip=True,
            )
        }

    @classmethod
    def tearDownClass(cls) -> None:
        cls.tmpdir.cleanup()

    def test_struct_06_induction_roundtrip(self) -> None:
        r = self.results["struct_06_ind_add_zero"]
        d = r.discourse
        self.assertEqual(r.roundtrip_status, "PROVED")
        self.assertTrue(r.trust.round_trip_verified)
        self.assertTrue(r.trust.derivation_certified)
        self.assertTrue(r.trust.exposition_semantically_certified)
        self.assertEqual(r.trust.highest_status().value, "ROUND_TRIP_VERIFIED")
        self.assertEqual(r.trust.unresolved_obligations, [])
        self.assertTrue(d.justification_complete)
        self.assertEqual(d.discourse_notes, [])
        self.assertIn("By induction on n:", d.controlled_discourse)
        self.assertIn("Base case: (0 + 0) = 0.", d.controlled_discourse)
        self.assertIn("Inductive step (k, ih): ((k + 1) + 0) = (k + 1).", d.controlled_discourse)
        ind = [s for s in r.derivation.all_steps_flat() if s.rule == "induction"]
        self.assertEqual(len(ind), 1)
        cert = ind[0].induction_data
        self.assertIsNotNone(cert)
        self.assertEqual(cert.induction_var, "n")
        self.assertTrue(cert.motive_is_goal)
        self.assertEqual(cert.motive_head, "Nat.rec")
        # Branch sub-traces are genuinely decoded, never fabricated placeholders.
        self.assertTrue(ind[0].branches[0])
        self.assertTrue(ind[0].branches[1])
        self.assertNotIn("Base case n = 0 holds", [s.statement for s in ind[0].branches[0]])
        parsed = parse_discourse(d.controlled_discourse)
        errors = [dg for dg in parsed.diagnostics if dg.severity.name == "ERROR"]
        self.assertEqual(errors, [])

    def test_struct_07_induction_roundtrip(self) -> None:
        r = self.results["struct_07_ind_zero_add"]
        d = r.discourse
        self.assertEqual(r.roundtrip_status, "PROVED")
        self.assertTrue(r.trust.round_trip_verified)
        self.assertTrue(d.justification_complete)
        self.assertEqual(d.discourse_notes, [])
        self.assertIn("By induction on n:", d.controlled_discourse)
        self.assertIn("Base case: (0 + 0) = 0.", d.controlled_discourse)
        self.assertIn("Inductive step (k, ih): (0 + (k + 1)) = (k + 1).", d.controlled_discourse)
        ind = [s for s in r.derivation.all_steps_flat() if s.rule == "induction"]
        self.assertEqual(len(ind), 1)
        self.assertTrue(ind[0].induction_data.motive_is_goal)

    def test_struct_04_case_split_regression(self) -> None:
        r = self.results["struct_04_case_sign"]
        d = r.discourse
        self.assertEqual(r.roundtrip_status, "PROVED")
        self.assertTrue(r.trust.round_trip_verified)
        self.assertTrue(d.justification_complete)
        self.assertIn("Consider two cases: x >= 0.", d.controlled_discourse)
        self.assertIn("Case 1 (h_pos):", d.controlled_discourse)
        self.assertIn("Case 2 (h_neg):", d.controlled_discourse)

    def test_struct_05_honest_disclosure(self) -> None:
        # Conjunction of two cross-theorem subproofs: kernel-proved, but the
        # derivation is honestly NOT expressed as discourse (note path).
        r = self.results["struct_05_nested_cases"]
        d = r.discourse
        self.assertEqual(r.roundtrip_status, "PROVED")
        self.assertTrue(r.trust.round_trip_verified)
        self.assertFalse(d.justification_complete)
        self.assertTrue(d.discourse_notes)
        self.assertIn("DERIVATION_NOT_EXPRESSED_IN_DISCOURSE", r.trust.unresolved_obligations)
        self.assertNotIn("By induction on", d.controlled_discourse)
        self.assertNotIn("Consider two cases", d.controlled_discourse)


if __name__ == "__main__":
    unittest.main()
