"""Round 8 Non-Scalar Certification Test Suite (M3, OB-R4-02 advancement).

Tests the certified exact 2x2 matrix fragment (`Morph.MatCert`):

1. Forward certification: matrix identities compile to `lean-core` Lean whose
   `validateMatStmtCert ... = true` obligation is discharged by the kernel
   (`decide`) and whose `MatSemanticallyEquivalent` conclusion is derived from
   the kernel-checked `validateMatStmtCert_sound` theorem.  Covers matrix
   equality (`.meq`), scalar equality over det/trace (`.seq`), nested
   transpose, and assumption folding (`.impP`).
2. Honest boundaries: 3x3 matrices, matrix literals, scalar literals, bare
   scalar binders, and mixed entry types are explicitly reported as outside
   the certified fragment (never silently certified, never silently dropped).
3. Kernel adversarial checks: corrupted certificates and mutated statements
   are rejected by Lean's `decide`; renamed binders validate positively
   (the validator derives binder correspondence from the `forallMat`
   structure itself).
4. Reverse decoding: `Morph.Mat2.det/trace/transpose/mk` heads and
   `Morph.Mat2` binder types decode to fragment AST nodes and round-trip.
5. Scalar-path non-interference: scalar translation certificates are
   unchanged and the `MorphMatrixCert` import is emitted only when the matrix
   fragment actually applies.
"""

from __future__ import annotations

import subprocess
import tempfile
import unittest
from pathlib import Path

from src.morph.diagnostics import ProofStatus
from src.morph.pipeline import MorphCompiler
from src.morph.reverse.reverse_pipeline import MorphReverseCompiler
from src.morph.types import INT, Mat2Type

REPO_ROOT = Path(__file__).resolve().parents[1]


def _run_lean_stdin(code: str) -> int:
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=str(REPO_ROOT),
        input=code,
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    return proc.returncode


class TestMatrixForwardCertification(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.compiler = MorphCompiler(REPO_ROOT, profile="lean-core")

    def _compile(self, src: str):
        return self.compiler.compile_and_verify(src, verify=True)

    def test_mat_dist_proved_with_kernel_checked_matrix_cert(self) -> None:
        res = self._compile(
            """
def mat_dist(A: Mat2[Int], B: Mat2[Int], C: Mat2[Int]) -> Prop:
    h1 = have((A + B) * C == A * C + B * C)
    return h1
"""
        )
        self.assertEqual(res.status, ProofStatus.PROVED)
        mc = res.matrix_certificate
        self.assertIsNotNone(mc)
        assert mc is not None
        self.assertTrue(mc.supported)
        self.assertEqual(mc.elem_lean, "Int")
        self.assertEqual(mc.binder_map, (("A", "A"), ("B", "B"), ("C", "C")))
        # Certificate structure: distributivity as meq over madd/mmul.
        self.assertIn(
            ".meq (.mmul (.madd .mvar .mvar) .mvar)",
            mc.cert_lean,
        )
        # Kernel-enforced obligations present in the emitted Lean.
        self.assertIn("import MorphMatrixCert", res.lean_code)
        self.assertIn("mat_dist_mat_cert_valid", res.lean_code)
        self.assertIn("mat_dist_mat_sem_equiv", res.lean_code)
        self.assertIn("validateMatStmtCert_sound", res.lean_code)
        # Full trust chain incl. kernel verification of the decide obligation.
        self.assertTrue(res.trust_stages.kernel_verified)
        self.assertTrue(res.trust_stages.semantically_certified)

    def test_det_mul_scalar_equality_cert(self) -> None:
        res = self._compile(
            """
def det_mul(A: Mat2[Int], B: Mat2[Int]) -> Prop:
    h1 = have(det(A * B) == det(A) * det(B))
    return h1
"""
        )
        self.assertEqual(res.status, ProofStatus.PROVED)
        mc = res.matrix_certificate
        self.assertIsNotNone(mc)
        assert mc is not None
        self.assertTrue(mc.supported)
        self.assertIn(
            ".seq (.sdet (.mmul .mvar .mvar)) (.smul (.sdet .mvar) (.sdet .mvar))",
            mc.cert_lean,
        )

    def test_trace_additivity_cert(self) -> None:
        res = self._compile(
            """
def trace_add(A: Mat2[Int], B: Mat2[Int]) -> Prop:
    h1 = have(trace(A + B) == trace(A) + trace(B))
    return h1
"""
        )
        self.assertEqual(res.status, ProofStatus.PROVED)
        mc = res.matrix_certificate
        self.assertIsNotNone(mc)
        assert mc is not None
        self.assertTrue(mc.supported)
        self.assertIn(
            ".seq (.strace (.madd .mvar .mvar)) (.sadd (.strace .mvar) (.strace .mvar))",
            mc.cert_lean,
        )

    def test_transpose_involution_cert(self) -> None:
        # Regression: entrywise simp can close the goal before grind runs;
        # the tactic sequence must not fail with "no goals to be solved".
        res = self._compile(
            """
def transpose_involution(A: Mat2[Int]) -> Prop:
    h1 = have(transpose(transpose(A)) == A)
    return h1
"""
        )
        self.assertEqual(res.status, ProofStatus.PROVED)
        mc = res.matrix_certificate
        self.assertIsNotNone(mc)
        assert mc is not None
        self.assertTrue(mc.supported)
        self.assertIn(".meq (.mtr (.mtr .mvar)) .mvar", mc.cert_lean)

    def test_det_transpose_cert(self) -> None:
        res = self._compile(
            """
def det_transpose(A: Mat2[Int]) -> Prop:
    h1 = have(det(transpose(A)) == det(A))
    return h1
"""
        )
        self.assertEqual(res.status, ProofStatus.PROVED)
        mc = res.matrix_certificate
        self.assertIsNotNone(mc)
        assert mc is not None
        self.assertTrue(mc.supported)
        self.assertIn(".seq (.sdet (.mtr .mvar)) (.sdet .mvar)", mc.cert_lean)

    def test_assumption_folds_to_imp_cert(self) -> None:
        res = self._compile(
            """
def comm_det(A: Mat2[Int], B: Mat2[Int]) -> Prop:
    h1 = assume(A * B == B * A)
    h2 = have(det(A * B) == det(B * A))
    return h2
"""
        )
        self.assertEqual(res.status, ProofStatus.PROVED)
        mc = res.matrix_certificate
        self.assertIsNotNone(mc)
        assert mc is not None
        self.assertTrue(mc.supported)
        self.assertIn(".impP (.meq (.mmul .mvar .mvar) (.mmul .mvar .mvar))", mc.cert_lean)
        self.assertIn(".seq (.sdet (.mmul .mvar .mvar)) (.sdet (.mmul .mvar .mvar))", mc.cert_lean)

    def test_nat_entries_supported(self) -> None:
        # Nat entry types are inside fragment v1 (no truncated-subtraction
        # hazards: the fragment uses +, *, det/trace over Nat via Mat2 Nat).
        res = self._compile(
            """
def trace_add_nat(A: Mat2[Nat], B: Mat2[Nat]) -> Prop:
    h1 = have(trace(A + B) == trace(B + A))
    return h1
"""
        )
        self.assertEqual(res.status, ProofStatus.PROVED)
        mc = res.matrix_certificate
        self.assertIsNotNone(mc)
        assert mc is not None
        self.assertTrue(mc.supported)
        self.assertEqual(mc.elem_lean, "Nat")


class TestMatrixHonestBoundaries(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.compiler = MorphCompiler(REPO_ROOT, profile="lean-core")

    def _compile(self, src: str):
        return self.compiler.compile_and_verify(src, verify=True)

    def test_3x3_matrices_unsupported(self) -> None:
        res = self._compile(
            """
def neg_3x3(A: Matrix[3, Int], B: Matrix[3, Int]) -> Prop:
    h1 = have(A + B == B + A)
    return h1
"""
        )
        mc = res.matrix_certificate
        self.assertIsNotNone(mc)
        assert mc is not None
        self.assertFalse(mc.supported)
        self.assertTrue(mc.reason)  # explicit unresolved reason, never silent

    def test_matrix_literals_unsupported(self) -> None:
        res = self._compile(
            """
def neg_literal(A: Mat2[Int]) -> Prop:
    h1 = have(mat2(1, 2, 3, 4) + A == A + mat2(1, 2, 3, 4))
    return h1
"""
        )
        mc = res.matrix_certificate
        self.assertIsNotNone(mc)
        assert mc is not None
        self.assertFalse(mc.supported)
        self.assertTrue(mc.reason)

    def test_mixed_entry_types_rejected_at_typecheck(self) -> None:
        res = self._compile(
            """
def neg_mixed(A: Mat2[Int], B: Mat2[Rat]) -> Prop:
    h1 = have(A + B == B + A)
    return h1
"""
        )
        self.assertNotEqual(res.status, ProofStatus.PROVED)
        codes = [d.code for d in res.diagnostics]
        self.assertIn("MATRIX_ELEMENT_TYPE_MISMATCH", codes)

    def test_scalar_literal_outside_fragment(self) -> None:
        # Provable by the oracle path, but the deep matrix certificate
        # honestly reports the scalar literal as outside fragment v1.
        res = self._compile(
            """
def neg_scalar_literal(A: Mat2[Int]) -> Prop:
    h1 = have(trace(A) + 1 == 1 + trace(A))
    return h1
"""
        )
        self.assertEqual(res.status, ProofStatus.PROVED)
        mc = res.matrix_certificate
        self.assertIsNotNone(mc)
        assert mc is not None
        self.assertFalse(mc.supported)
        self.assertTrue(mc.reason)

    def test_bare_scalar_binder_outside_fragment(self) -> None:
        res = self._compile(
            """
def neg_bare_scalar(A: Mat2[Int], n: Int) -> Prop:
    h1 = have(det(A) + n == n + det(A))
    return h1
"""
        )
        self.assertEqual(res.status, ProofStatus.PROVED)
        mc = res.matrix_certificate
        self.assertIsNotNone(mc)
        assert mc is not None
        self.assertFalse(mc.supported)


class TestMatrixKernelAdversarial(unittest.TestCase):
    """Lean-kernel-level checks on the `Morph.MatCert` validator itself."""

    _BASE = """
import MorphMatrixCert
open Morph.MatCert

def srcDist : MatProp Int :=
  (.forallMat "A" (.forallMat "B" (.forallMat "C"
    (.meq (.mmul (.madd (.mvar "A") (.mvar "B")) (.mvar "C"))
          (.madd (.mmul (.mvar "A") (.mvar "C")) (.mmul (.mvar "B") (.mvar "C")))))))
def tgtDist : MatProp Int := srcDist
"""

    def test_valid_cert_accepted_by_kernel(self) -> None:
        code = self._BASE + """
def certDist : MatStmtCert :=
  { propCert := (.forallMat (.forallMat (.forallMat
      (.meq (.mmul (.madd .mvar .mvar) .mvar)
            (.madd (.mmul .mvar .mvar) (.mmul .mvar .mvar)))))) }
example : validateMatStmtCert srcDist tgtDist certDist = true := by decide
"""
        self.assertEqual(_run_lean_stdin(code), 0)

    def test_corrupted_cert_rejected_by_kernel(self) -> None:
        # Last `.mvar` replaced by a mismatched constructor shape: the kernel
        # must refuse to validate the corrupted certificate.
        code = self._BASE + """
def certCorrupt : MatStmtCert :=
  { propCert := (.forallMat (.forallMat (.forallMat
      (.meq (.mmul (.msub .mvar .mvar) .mvar)
            (.madd (.mmul .mvar .mvar) (.mmul .mvar .mvar)))))) }
example : validateMatStmtCert srcDist tgtDist certCorrupt = true := by decide
"""
        self.assertNotEqual(_run_lean_stdin(code), 0)
        code_false = self._BASE + """
def certCorrupt : MatStmtCert :=
  { propCert := (.forallMat (.forallMat (.forallMat
      (.meq (.mmul (.msub .mvar .mvar) .mvar)
            (.madd (.mmul .mvar .mvar) (.mmul .mvar .mvar)))))) }
example : validateMatStmtCert srcDist tgtDist certCorrupt = false := by decide
"""
        self.assertEqual(_run_lean_stdin(code_false), 0)

    def test_mutated_statement_rejected_by_kernel(self) -> None:
        # Mutated target: RHS summands reordered into a non-equivalent shape
        # (`A*C + C*B` instead of `A*C + B*C`).  Statement mutation MUST be
        # caught even though the certificate structure looks plausible.
        code = self._BASE + """
def tgtMutated : MatProp Int :=
  (.forallMat "A" (.forallMat "B" (.forallMat "C"
    (.meq (.mmul (.madd (.mvar "A") (.mvar "B")) (.mvar "C"))
          (.madd (.mmul (.mvar "A") (.mvar "C")) (.mmul (.mvar "C") (.mvar "B")))))))
def certDist : MatStmtCert :=
  { propCert := (.forallMat (.forallMat (.forallMat
      (.meq (.mmul (.madd .mvar .mvar) .mvar)
            (.madd (.mmul .mvar .mvar) (.mmul .mvar .mvar)))))) }
example : validateMatStmtCert srcDist tgtMutated certDist = true := by decide
"""
        self.assertNotEqual(_run_lean_stdin(code), 0)

    def test_renamed_binders_validate_positively(self) -> None:
        # The validator derives binder correspondence from the forallMat
        # structure itself: renamed target binders are a positive feature.
        code = self._BASE + """
def tgtRenamed : MatProp Int :=
  (.forallMat "X" (.forallMat "Y" (.forallMat "Z"
    (.meq (.mmul (.madd (.mvar "X") (.mvar "Y")) (.mvar "Z"))
          (.madd (.mmul (.mvar "X") (.mvar "Z")) (.mmul (.mvar "Y") (.mvar "Z")))))))
def certDist : MatStmtCert :=
  { propCert := (.forallMat (.forallMat (.forallMat
      (.meq (.mmul (.madd .mvar .mvar) .mvar)
            (.madd (.mmul .mvar .mvar) (.mmul .mvar .mvar)))))) }
example : validateMatStmtCert srcDist tgtRenamed certDist = true := by decide
theorem distRenamed_sem_equiv :
    MatSemanticallyEquivalent srcDist tgtRenamed :=
  validateMatStmtCert_sound _ _ _ (by decide : validateMatStmtCert srcDist tgtRenamed certDist = true)
"""
        self.assertEqual(_run_lean_stdin(code), 0)

    def test_capture_attempt_rejected_by_kernel(self) -> None:
        # Real binder capture: the target's inner binder `X` shadows the
        # target name already used by the source's outer binder `A`.  Under
        # the shadowed denotation `∀X∀X. X = X` is TRUE (inner binder wins)
        # while `∀A∀B. A = B` is FALSE, so the propositions are genuinely
        # non-equivalent; `noBinderCapture` must reject the naive
        # correspondence that the body structure alone would accept.
        code = """
import MorphMatrixCert
open Morph.MatCert

def srcCap : MatProp Int :=
  (.forallMat "A" (.forallMat "B" (.meq (.mvar "A") (.mvar "B"))))
def tgtCap : MatProp Int :=
  (.forallMat "X" (.forallMat "X" (.meq (.mvar "X") (.mvar "X"))))
def certCap : MatStmtCert :=
  { propCert := (.forallMat (.forallMat (.meq .mvar .mvar))) }
example : validateMatStmtCert srcCap tgtCap certCap = true := by decide
"""
        self.assertNotEqual(_run_lean_stdin(code), 0)
        # The validator honestly reports `false` for the captured pair.
        code_false = code.replace("= true := by decide", "= false := by decide")
        self.assertEqual(_run_lean_stdin(code_false), 0)

    def test_pure_renaming_is_not_capture(self) -> None:
        # Renaming every binder injectively (A,B -> X,Y) is a sound
        # correspondence and must validate positively; the earlier capture
        # guard must not over-reject genuine renamings.
        code = """
import MorphMatrixCert
open Morph.MatCert

def srcRen : MatProp Int :=
  (.forallMat "A" (.forallMat "B" (.meq (.mvar "A") (.mvar "B"))))
def tgtRen : MatProp Int :=
  (.forallMat "X" (.forallMat "Y" (.meq (.mvar "X") (.mvar "Y"))))
def certRen : MatStmtCert :=
  { propCert := (.forallMat (.forallMat (.meq .mvar .mvar))) }
example : validateMatStmtCert srcRen tgtRen certRen = true := by decide
"""
        self.assertEqual(_run_lean_stdin(code), 0)


class TestMatrixReverseDecoding(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.compiler = MorphReverseCompiler(REPO_ROOT, profile="lean-core")

    _LEAN = """
import MorphRuntime

theorem mt_det_transpose (A : Morph.Mat2 Int) :
    Morph.Mat2.det (Morph.Mat2.transpose A) = Morph.Mat2.det A := by
  cases A
  simp only [Morph.Mat2.det, Morph.Mat2.transpose]
  grind

theorem mt_trace_id (A : Morph.Mat2 Int) :
    Morph.Mat2.trace (Morph.Mat2.mk 1 0 0 1) + Morph.Mat2.trace A = Morph.Mat2.trace A + 2 := by
  simp only [Morph.Mat2.trace]
  grind
"""

    def _decompile(self, name: str):
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "mt_probe.lean"
            p.write_text(self._LEAN, encoding="utf-8")
            results = self.compiler.decompile_lean_file(
                p, theorem_names=[name], level="exposition", roundtrip=True
            )
        self.assertEqual(len(results), 1)
        return results[0]

    def test_mat2_heads_and_types_decode(self) -> None:
        r = self._decompile("mt_det_transpose")
        dec = r.decoded
        self.assertIsNotNone(dec)
        assert dec is not None
        self.assertTrue(dec.fully_decoded)
        # Binder type decoded as Mat2Type(Int)
        self.assertEqual(len(dec.binders), 1)
        self.assertIsInstance(dec.binders[0].ty, Mat2Type)
        assert isinstance(dec.binders[0].ty, Mat2Type)
        self.assertEqual(dec.binders[0].ty.elem, INT)
        concl = dec.to_dict()["conclusion"]
        self.assertIn("det(transpose(A))", concl)
        self.assertIn("det(A)", concl)

    def test_mat2_mk_literal_decodes(self) -> None:
        r = self._decompile("mt_trace_id")
        dec = r.decoded
        self.assertIsNotNone(dec)
        assert dec is not None
        self.assertTrue(dec.fully_decoded)
        self.assertIn("trace(mat2(1, 0, 0, 1))", dec.to_dict()["conclusion"])

    def test_roundtrip_proved(self) -> None:
        r = self._decompile("mt_det_transpose")
        self.assertEqual(r.roundtrip_status, ProofStatus.PROVED)
        self.assertTrue(r.trust.lean_kernel_verified)
        self.assertTrue(r.trust.clean_axioms)
        self.assertTrue(r.trust.round_trip_verified)


class TestScalarPathUnaffected(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.compiler = MorphCompiler(REPO_ROOT, profile="lean-core")

    def test_scalar_cert_still_supported_matrix_unsupported(self) -> None:
        res = self.compiler.compile_and_verify(
            """
def sq_expand(a: Int, b: Int) -> Prop:
    h1 = have((a + b) * (a + b) == a * a + 2 * a * b + b * b)
    return h1
""",
            verify=True,
        )
        self.assertEqual(res.status, ProofStatus.PROVED)
        self.assertIsNotNone(res.translation_certificate)
        assert res.translation_certificate is not None
        self.assertTrue(res.translation_certificate.supported)
        mc = res.matrix_certificate
        self.assertIsNotNone(mc)
        assert mc is not None
        self.assertFalse(mc.supported)
        # Scalar-only output must not import the matrix certification module.
        self.assertNotIn("MorphMatrixCert", res.lean_code)
        self.assertNotIn("_mat_cert", res.lean_code)


if __name__ == "__main__":
    unittest.main()
