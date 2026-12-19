"""Unit, desugaring-invariant, hygiene/collision, negative, and kernel tests for anonymous `Since` syntax."""

from __future__ import annotations

import os
import re
import unittest
from pathlib import Path

from morph.frontends.discourse_frontend import _split_anonymous_since, parse_discourse
from morph.pipeline import MorphCompiler, ProofStatus, verify_lean_code


def _strip_fingerprint(code: str) -> str:
    return "\n".join(ln for ln in code.splitlines() if not ln.startswith("-- source fingerprint:"))


def _extract_emitted_prop(lean_code: str, thm_name: str) -> str:
    m = re.search(rf"theorem\s+{re.escape(thm_name)}\s*(.*?)\s*:=\s*by", lean_code, re.S)
    if not m:
        return ""
    sig = m.group(1).strip()
    if sig.startswith(":"):
        return sig[1:].strip()
    depth = 0
    for i, ch in enumerate(sig):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch == ":" and depth == 0:
            return f"∀ {sig[:i].strip()}, {sig[i + 1 :].strip()}"
    return ""


class TestAnonymousSinceSyntax(unittest.TestCase):
    def setUp(self) -> None:
        self.compiler = MorphCompiler(profile="lean-mathlib")

    def test_desugaring_invariant_tex_and_discourse(self) -> None:
        tex_anon = (
            "\\begin{theorem}[t08_desugar]\n\\forall a, b \\in \\mathbb{R}, 2*a*b \\le a^2 + b^2\n\\end{theorem}\n"
            "\\begin{proof}\nHave h: (a - b)^2 >= 0.\nSince h, 2*a*b <= a^2 + b^2.\nQED.\n\\end{proof}\n"
        )
        tex_named = (
            "\\begin{theorem}[t08_desugar]\n\\forall a, b \\in \\mathbb{R}, 2*a*b \\le a^2 + b^2\n\\end{theorem}\n"
            "\\begin{proof}\nHave h: (a - b)^2 >= 0.\nSince h, h_since_1: 2*a*b <= a^2 + b^2.\nQED.\n\\end{proof}\n"
        )
        ra = self.compiler.compile_and_verify(tex_anon, proof_frontend="tex", verify=False)
        rn = self.compiler.compile_and_verify(tex_named, proof_frontend="tex", verify=False)
        self.assertEqual(ra.status, ProofStatus.TYPED)
        self.assertEqual(rn.status, ProofStatus.TYPED)
        self.assertEqual(_strip_fingerprint(ra.lean_code), _strip_fingerprint(rn.lean_code))

        # Multi-premise with parenthesized comma inside implies(P, Q)
        disc_anon = (
            "Theorem imp_desugar:\nLet P, Q in Prop.\nAssume h1: P.\nAssume h2: implies(P, Q).\nGoal: implies(P, Q).\n"
            "Since h1, h2, implies(P, Q).\nQED.\n"
        )
        disc_named = (
            "Theorem imp_desugar:\nLet P, Q in Prop.\nAssume h1: P.\nAssume h2: implies(P, Q).\nGoal: implies(P, Q).\n"
            "Since h1, h2, h_since_1: implies(P, Q).\nQED.\n"
        )
        ria = self.compiler.compile_and_verify(disc_anon, proof_frontend="discourse", verify=False)
        rin = self.compiler.compile_and_verify(disc_named, proof_frontend="discourse", verify=False)
        self.assertEqual(ria.status, ProofStatus.TYPED)
        self.assertEqual(rin.status, ProofStatus.TYPED)
        self.assertEqual(_strip_fingerprint(ria.lean_code), _strip_fingerprint(rin.lean_code))

    def test_hygienic_fresh_names_avoid_earlier_later_and_binder_collisions(self) -> None:
        earlier = (
            "\\begin{theorem}[col_earlier]\n\\forall a, b \\in \\mathbb{R}, 2*a*b \\le a^2 + b^2\n\\end{theorem}\n"
            "\\begin{proof}\nHave h_since_1: 0 <= (a - b)^2.\nSince h_since_1, 2*a*b <= a^2 + b^2.\nQED.\n\\end{proof}\n"
        )
        r1 = self.compiler.compile_and_verify(earlier, proof_frontend="tex", verify=False)
        self.assertEqual(r1.status, ProofStatus.TYPED)
        self.assertIn("have h_since_2 :", r1.lean_code)

        later = (
            "Theorem col_later:\nLet x in Real.\nGoal: 0 <= x^2 + 1.\n"
            "Have h0: 0 <= x^2.\nSince h0, 0 <= x^2 + 1.\nHave h_since_1: 0 <= x^2 + 1.\nQED.\n"
        )
        r2 = self.compiler.compile_and_verify(later, proof_frontend="discourse", verify=False)
        self.assertEqual(r2.status, ProofStatus.TYPED)
        self.assertIn("have h_since_2 :", r2.lean_code)
        self.assertIn("have h_since_1 :", r2.lean_code)

        binder = (
            "Theorem col_binder:\nLet h_since_1 in Real.\nGoal: 0 <= h_since_1^2 + 1.\n"
            "Have h0: 0 <= h_since_1^2.\nSince h0, 0 <= h_since_1^2 + 1.\nQED.\n"
        )
        r3 = self.compiler.compile_and_verify(binder, proof_frontend="discourse", verify=False)
        self.assertEqual(r3.status, ProofStatus.TYPED)
        self.assertIn("have h_since_2 :", r3.lean_code)

    def test_explicit_name_since_semantics_preserved(self) -> None:
        src = (
            "Theorem exp_named:\nLet x in Real.\nGoal: 0 < x^2 + 2.\n"
            "Have h0: 0 <= x^2.\nSince h0, my_step: 0 < x^2 + 1.\nSince my_step, final_step: 0 < x^2 + 2.\nQED.\n"
        )
        res = self.compiler.compile_and_verify(src, proof_frontend="discourse", verify=False)
        self.assertEqual(res.status, ProofStatus.TYPED)
        self.assertIn("have my_step :", res.lean_code)
        self.assertIn("have final_step :", res.lean_code)

    def test_ambiguous_prose_scope_and_malformed_cases_rejected(self) -> None:
        self.assertIsNone(_split_anonymous_since("Since m is an integer, 5*m - 8 < 5*m + 11."))
        self.assertIsNone(_split_anonymous_since("Since 25 + 144 = 169, 5^2 + 12^2 = 13^2."))
        self.assertIsNone(_split_anonymous_since("Since , 0 <= x^2."))
        self.assertIsNone(_split_anonymous_since("Since h1, a <= b, b <= c."))
        self.assertIsNone(_split_anonymous_since("Since h1, h2: 0 <= x^2."))

        negatives = [
            ("unknown_dep", "\\begin{theorem}[t]\n\\forall x \\in \\mathbb{R}, 0 \\le x^2\n\\end{theorem}\n\\begin{proof}\nSince h_missing, 0 <= x^2.\nQED.\n\\end{proof}\n", "tex"),
            ("closed_branch_dep", "Theorem t:\nLet x in Real.\nGoal: 0 <= x^2.\nConsider two cases: 0 <= x.\nCase 1 (hpos):\n  Have h_in: 0 <= x^2.\nCase 2 (hneg):\n  Have h_in2: 0 <= x^2.\nQED.\nSince h_in, 0 <= x^2.\nQED.\n", "discourse"),
            ("prose_since", "\\begin{theorem}[t]\n\\forall m \\in \\mathbb{Z}, 5*m - 8 < 5*m + 11\n\\end{theorem}\n\\begin{proof}\nSince m is an integer, 5*m - 8 < 5*m + 11.\nQED.\n\\end{proof}\n", "tex"),
            ("eq_premise", "\\begin{theorem}[t]\n5^2 + 12^2 = 13^2\n\\end{theorem}\n\\begin{proof}\nSince 25 + 144 = 169, 5^2 + 12^2 = 13^2.\nQED.\n\\end{proof}\n", "tex"),
            ("empty_premise", "\\begin{theorem}[t]\n\\forall x \\in \\mathbb{R}, 0 \\le x^2\n\\end{theorem}\n\\begin{proof}\nSince , 0 <= x^2.\nQED.\n\\end{proof}\n", "tex"),
            ("multi_clause_ambig", "\\begin{theorem}[t]\n\\forall a, b, c \\in \\mathbb{R}, a \\le b \\to b \\le c \\to a \\le c\n\\end{theorem}\n\\begin{proof}\nSince h_1, a <= b, b <= c.\nQED.\n\\end{proof}\n", "tex"),
            ("malformed_colon", "\\begin{theorem}[t]\n\\forall x \\in \\mathbb{R}, 0 \\le x^2\n\\end{theorem}\n\\begin{proof}\nHave h1: 0 <= x^2.\nSince h1, h2: 0 <= x^2: 0 <= x^2.\nQED.\n\\end{proof}\n", "tex"),
        ]
        for name, src, fe in negatives:
            with self.subTest(case=name):
                res = self.compiler.compile_and_verify(src, proof_frontend=fe, verify=False)
                self.assertEqual(res.status, ProofStatus.OPEN, f"{name} unexpectedly accepted")
        # Also verify direct parse_discourse emits UNRECOGNIZED_DISCOURSE on prose
        pr = parse_discourse("Theorem t:\nLet m in Int.\nGoal: 5*m - 8 < 5*m + 11.\nSince m is an integer, 5*m - 8 < 5*m + 11.\nQED.\n")
        self.assertTrue(any(d.code == "UNRECOGNIZED_DISCOURSE" for d in pr.diagnostics))


@unittest.skipUnless(
    os.environ.get("MORPH_LEAN_WORKSPACE") and Path(os.environ["MORPH_LEAN_WORKSPACE"]).exists(),
    "Requires MORPH_LEAN_WORKSPACE with Mathlib for Lean kernel verification",
)
class TestAnonymousSinceKernelVerification(unittest.TestCase):
    def setUp(self) -> None:
        self.workspace = Path(os.environ["MORPH_LEAN_WORKSPACE"])
        self.compiler = MorphCompiler(profile="lean-mathlib", repo_root=self.workspace)

    def _assert_exact_iff(self, res, expected_prop: str, want_exact: bool) -> None:
        emitted_prop = _extract_emitted_prop(res.lean_code, res.theorem_name)
        self.assertTrue(emitted_prop)
        check_code = (
            res.lean_code
            + f"\n\ntheorem _exact_iff : ({expected_prop}) ↔ ({emitted_prop}) := by\n  exact Iff.rfl\n"
            + f"\nexample : ({expected_prop}) := by\n  exact (_exact_iff).mpr @MorphGenerated.{res.theorem_name}\n"
            + "\n#print axioms _exact_iff\n"
        )
        ver = verify_lean_code(check_code, "_exact_iff", res.source_map, self.workspace)
        self.assertEqual(bool(ver.succeeded), want_exact)

    def test_valid_anonymous_since_kernel_exact_clean(self) -> None:
        src = (
            "\\begin{theorem}[t08_anon]\n\\forall a, b \\in \\mathbb{R}, 2*a*b \\le a^2 + b^2\n\\end{theorem}\n"
            "\\begin{proof}\nHave h: (a - b)^2 >= 0.\nSince h, 2*a*b <= a^2 + b^2.\nQED.\n\\end{proof}\n"
        )
        res = self.compiler.compile_and_verify(src, proof_frontend="tex", verify=True)
        self.assertIn(res.status, (ProofStatus.PROVED, ProofStatus.CERTIFIED))
        self.assertIsNotNone(res.axiom_audit)
        self.assertTrue(res.axiom_audit.clean)
        self._assert_exact_iff(res, "∀ a b : ℝ, 2 * a * b ≤ a ^ 2 + b ^ 2", want_exact=True)
        self._assert_exact_iff(res, "∀ a b : ℝ, 3 * a * b ≤ a ^ 2 + b ^ 2", want_exact=False)

    def test_false_anonymous_since_rejected_by_kernel(self) -> None:
        src = (
            "\\begin{theorem}[t08_false]\n\\forall a, b \\in \\mathbb{R}, 2*a*b > a^2 + b^2\n\\end{theorem}\n"
            "\\begin{proof}\nHave h: (a - b)^2 >= 0.\nSince h, 2*a*b > a^2 + b^2.\nQED.\n\\end{proof}\n"
        )
        res = self.compiler.compile_and_verify(src, proof_frontend="tex", verify=True)
        self.assertEqual(res.status, ProofStatus.OPEN)


if __name__ == "__main__":
    unittest.main()
