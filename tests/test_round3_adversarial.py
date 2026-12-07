"""Round 3 Adversarial Mutation Validation Suite (Section 9).

Tests all 12 required mutation categories and measures exact detection coverage:
M1.  Quantifier reversal (`∀ x, ∃ y` -> `∃ y, ∀ x`)
M2.  Binder capture (inner quantifier capturing outer variable / colliding target binder in certificate)
M3.  Altered constants (`2ab` -> `3ab`)
M4.  Strict / non-strict inequality substitution (`<` -> `<=`)
M5.  Hidden hypotheses (adding extra `assume(...)` not in theorem statement)
M6.  Type substitution (`Real` -> `Int` or `Nat`)
M7.  Incorrect coercions (`Nat` truncating subtraction / `Int` truncating division)
M8.  Inconsistent assumptions (`a < b` and `b < a`)
M9.  False theorem references (fabricated Mathlib/MORPH declaration name)
M10. Dependency omission / invalid cross-scope reference
M11. Invalid proof scheduling (circular dependency / violating topological order in Lean `Admissible`)
M12. Corrupted translation certificates (tampered `Morph.Cert.StmtCert` rejected by Lean kernel `decide`!)
"""

from __future__ import annotations

import json
import subprocess
import unittest
from pathlib import Path

from src.morph.diagnostics import ProofStatus
from src.morph.pipeline import MorphCompiler

REPO_ROOT = Path(__file__).resolve().parents[1]


class TestRound3AdversarialMutations(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.compiler = MorphCompiler(REPO_ROOT, profile="lean-core")
        cls.ml_compiler = MorphCompiler(REPO_ROOT, profile="lean-mathlib")

    def _run_lean_core(self, code: str) -> int:
        proc = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            cwd=str(REPO_ROOT),
            input=code,
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        return proc.returncode

    def test_M01_quantifier_reversal_rejected(self) -> None:
        tex = r"\forall x \in \mathbb{Z}, \exists y \in \mathbb{Z}, x + y = 0"
        py_mut = """
def mut_qrev() -> Prop:
    h1 = have(exists(y, Int, forall(x, Int, x + y == 0)))
    return h1
"""
        res = self.compiler.compile_and_verify(py_mut, statement_source=tex, verify=True)
        self.assertNotEqual(res.status, ProofStatus.PROVED)
        self.assertIn("STATEMENT_MISMATCH", [d.code for d in res.diagnostics])

    def test_M02_binder_capture_rejected_in_compiler_and_lean_cert_validator(self) -> None:
        # 1. Compiler semantic audit rejects variable shadowing/capture
        py_mut = """
def mut_capture(x: Int) -> Prop:
    h1 = have(exists(x, Int, x == x), witness=0)
    return h1
"""
        res = self.compiler.compile_and_verify(py_mut, verify=True)
        self.assertNotEqual(res.status, ProofStatus.PROVED)
        self.assertIn("VARIABLE_SHADOWING", [d.code for d in res.diagnostics])

        # 2. Lean's Morph.Cert.validateStmtCert directly rejects binder capture (`∀ x, ∀ y, x = y` mapped to `∀ z, ∀ z, z = z`)!
        lean_probe = """
import MorphCertValidator
open Morph.Cert
def badSrc : SourceProp := .forallP "x" .int (.forallP "y" .int (.rel .eq (.var "x") (.var "y")))
def badTgt : TargetProp := .forallP "z" .int (.forallP "z" .int (.rel .eq (.var "z") (.var "z")))
def badCert : StmtCert := { initialBinders := [], propCert := .forallP .intToInt (.forallP .intToInt (.relDirect .var .var)) }
example : validateStmtCert badSrc badTgt badCert = false := by decide
"""
        self.assertEqual(self._run_lean_core(lean_probe), 0)

    def test_M03_altered_constants_rejected(self) -> None:
        tex = r"\forall a, b \in \mathbb{R}, 2ab \le a^2 + b^2"
        py_mut = """
def mut_const(a: Real, b: Real) -> Prop:
    h1 = have(3 * a * b <= a ** 2 + b ** 2)
    return h1
"""
        res = self.compiler.compile_and_verify(py_mut, statement_source=tex, verify=True)
        self.assertNotEqual(res.status, ProofStatus.PROVED)
        self.assertIn("STATEMENT_MISMATCH", [d.code for d in res.diagnostics])

    def test_M04_strict_nonstrict_substitution_rejected(self) -> None:
        tex = r"\forall a, b \in \mathbb{R}, 2ab < a^2 + b^2"
        py_mut = """
def mut_ineq(a: Real, b: Real) -> Prop:
    h1 = have(0 <= (a - b) ** 2)
    h2 = have(2 * a * b <= a ** 2 + b ** 2, using=[h1])
    return h2
"""
        res = self.compiler.compile_and_verify(py_mut, statement_source=tex, verify=True)
        self.assertNotEqual(res.status, ProofStatus.PROVED)
        self.assertIn("STATEMENT_MISMATCH", [d.code for d in res.diagnostics])

    def test_M05_hidden_hypothesis_rejected(self) -> None:
        tex = r"\forall a, b \in \mathbb{R}, 2ab \le a^2 + b^2"
        py_mut = """
def mut_hidden(a: Real, b: Real) -> Prop:
    h_secret = assume(0 < a)
    h1 = have(2 * a * b <= a ** 2 + b ** 2, using=[h_secret])
    return h1
"""
        res = self.compiler.compile_and_verify(py_mut, statement_source=tex, verify=True)
        self.assertNotEqual(res.status, ProofStatus.PROVED)
        self.assertIn("STATEMENT_MISMATCH", [d.code for d in res.diagnostics])

    def test_M06_type_substitution_rejected(self) -> None:
        tex = r"\forall a, b \in \mathbb{R}, (a - b)^2 = a^2 - 2ab + b^2"
        py_mut = """
def mut_type(a: Int, b: Int) -> Prop:
    h1 = have((a - b) ** 2 == a ** 2 - 2 * a * b + b ** 2)
    return h1
"""
        res = self.compiler.compile_and_verify(py_mut, statement_source=tex, verify=True)
        self.assertNotEqual(res.status, ProofStatus.PROVED)
        self.assertIn("STATEMENT_MISMATCH", [d.code for d in res.diagnostics])

    def test_M07_incorrect_coercion_nat_sub_and_int_div_rejected(self) -> None:
        py_nat = """
def mut_nat_sub(a: Nat, b: Nat) -> Prop:
    h1 = have((a - b) + b == a)
    return h1
"""
        res1 = self.compiler.compile_and_verify(py_nat, verify=True)
        self.assertNotEqual(res1.status, ProofStatus.PROVED)
        self.assertIn("NAT_SUBTRACTION_HAZARD", [d.code for d in res1.diagnostics])

        py_div = """
def mut_int_div(a: Int, b: Int) -> Prop:
    hb = assume(b != 0)
    h1 = have((a / b) * b == a, using=[hb])
    return h1
"""
        res2 = self.compiler.compile_and_verify(py_div, verify=True)
        self.assertNotEqual(res2.status, ProofStatus.PROVED)
        self.assertIn("INT_DIVISION_HAZARD", [d.code for d in res2.diagnostics])

    def test_M08_inconsistent_assumptions_rejected(self) -> None:
        py_mut = """
def mut_inconsistent(x: Real) -> Prop:
    h1 = assume(0 < x)
    h2 = assume(x < 0)
    h3 = have(x == 1, using=[h1, h2])
    return h3
"""
        res = self.compiler.compile_and_verify(py_mut, verify=True)
        self.assertNotEqual(res.status, ProofStatus.PROVED)
        self.assertIn("INCONSISTENT_ASSUMPTIONS", [d.code for d in res.diagnostics])

    def test_M09_false_theorem_reference_rejected(self) -> None:
        py_mut = """
def mut_fake_thm(a: Real, b: Real) -> Prop:
    h1 = by_theorem("nonexistent_fabricated_lemma_999", a, b, proves=(a == b))
    return h1
"""
        res = self.compiler.compile_and_verify(py_mut, verify=True)
        self.assertNotEqual(res.status, ProofStatus.PROVED)
        self.assertIn("UNKNOWN_THEOREM", [d.code for d in res.diagnostics])

    def test_M10_dependency_omission_and_missing_hypothesis_rejected(self) -> None:
        py_mut = """
def mut_dep_omit(a: Rat, b: Rat) -> Prop:
    h1 = have((a / b) * b == a)
    return h1
"""
        res = self.compiler.compile_and_verify(py_mut, verify=True)
        self.assertNotEqual(res.status, ProofStatus.PROVED)
        self.assertIn("MISSING_PROOF_OBLIGATION", [d.code for d in res.diagnostics])

    def test_M11_invalid_proof_scheduling_rejected(self) -> None:
        # 1. Circular schedule rejected by dependency scheduler
        py_cycle = """
def mut_sched_cycle(x: Int) -> Prop:
    h1 = have(x == x, using=[h2])
    h2 = have(x == x, using=[h1])
    return h1
"""
        res = self.compiler.compile_and_verify(py_cycle, verify=True)
        self.assertNotEqual(res.status, ProofStatus.PROVED)
        self.assertIn("CIRCULAR_DEPENDENCY", [d.code for d in res.diagnostics])

        # 2. Lean `Morph.Scheduling.Admissible` formally rejects reversed dependency order!
        lean_probe = """
import MorphScheduling
open Morph.Scheduling
def n1 : ProofNode Prop := { id := "h1", prop := True }
def n2 : ProofNode Prop := { id := "h2", prop := True, explicitDeps := ["h1"] }
example : ¬ Admissible [n2, n1] := by
  intro h
  cases h with
  | cons hno _ =>
    have hdep : dependsOn n1 n2 := Or.inl (by simp [n1, n2])
    exact hno n1 (by simp) hdep
"""
        self.assertEqual(self._run_lean_core(lean_probe), 0)

    def test_M12_corrupted_translation_certificate_rejected_by_lean_kernel(self) -> None:
        # Tampering with a certificate (e.g., swapping `<=` to `<` or flipping constants) MUST be rejected by Lean!
        lean_corrupt = """
import MorphCertValidator
open Morph.Cert
def srcP : SourceProp := .forallP "a" .rat (.rel .le (.var "a") (.var "a"))
def tgtTampered : TargetProp := .forallP "a" .rat (.rel .lt (.var "a") (.var "a"))
def certTampered : StmtCert := { initialBinders := [], propCert := .forallP .ratToRat (.relDirect .var .var) }
example : validateStmtCert srcP tgtTampered certTampered = true := by decide
"""
        # Lean's kernel MUST exit nonzero when trying to validate the corrupted certificate!
        self.assertNotEqual(self._run_lean_core(lean_corrupt), 0)

        # And conversely, Lean verifies that the validator returns `false` on the corrupted certificate:
        lean_rejects = """
import MorphCertValidator
open Morph.Cert
def srcP : SourceProp := .forallP "a" .rat (.rel .le (.var "a") (.var "a"))
def tgtTampered : TargetProp := .forallP "a" .rat (.rel .lt (.var "a") (.var "a"))
def certTampered : StmtCert := { initialBinders := [], propCert := .forallP .ratToRat (.relDirect .var .var) }
example : validateStmtCert srcP tgtTampered certTampered = false := by decide
"""
        self.assertEqual(self._run_lean_core(lean_rejects), 0)


if __name__ == "__main__":
    unittest.main()
