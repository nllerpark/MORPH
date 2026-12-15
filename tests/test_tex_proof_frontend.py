"""TeX proof-environment frontend tests.

Covers the two accepted proof shapes of the TeX frontend:

- P1: a theorem/lemma/proposition environment plus a `proof` environment.
  The theorem environment uniquely fixes name, binders, hypotheses, and
  conclusion; the proof environment contributes proof steps only (a matching
  `Goal:` restatement is allowed, any deviation is rejected).
- P2: a `proof`-environment-only document whose body is a complete controlled
  mathematical discourse document with TeX mathematics inline.

Also covers the proof-line TeX-to-discourse converter, the proof-environment
locator (structural rejections), span remapping onto original TeX source
lines, and end-to-end kernel-verified compilation of both shapes through the
real Lean 4 pipeline.

Every end-to-end test in `TestEndToEnd` was verified against the actual Lean
4 kernel via `MorphCompiler.compile_and_verify(..., verify=True)`.
"""

from __future__ import annotations

import unittest
from pathlib import Path

from src.morph.ast_nodes import CaseSplitStepAST, InductionStepAST
from src.morph.diagnostics import ProofStatus
from src.morph.frontends.tex_frontend import (
    TexParser,
    _locate_proof_env,
    _tex_convert_fragment,
    parse_tex_statement,
    tex_proof_to_discourse,
)
from src.morph.passes.lowering import lower_ast_to_ir
from src.morph.pipeline import MorphCompiler
from src.morph.semantics.tree_transducer import build_frontend_transducer_certificate

REPO_ROOT = Path(__file__).resolve().parents[1]


def diag_codes(result_diags) -> list[tuple[str, int | None]]:
    return [(d.code, d.span.line if d.span else None) for d in result_diags]


class TestProofLineConverter(unittest.TestCase):
    """Unit tests for the proof-line TeX fragment converter."""

    def conv(self, text: str):
        return _tex_convert_fragment(text, "t.tex", 1)

    def test_frac_exact_rational(self) -> None:
        conv, diags = self.conv(r"\frac{2}{3}")
        self.assertEqual(conv, "((2)/(3))")
        self.assertEqual(diags, [])

    def test_relations_and_products(self) -> None:
        conv, diags = self.conv(r"x \le y \ne z \cdot w")
        self.assertEqual(conv, "x <= y != z * w")
        self.assertEqual(diags, [])

    def test_logical_connectives_map_to_discourse_keywords(self) -> None:
        conv, diags = self.conv(r"P \wedge Q \vee \neg R")
        self.assertEqual(conv, "P  and  Q  or  not  R")
        self.assertEqual(diags, [])

    def test_blackboard_domains(self) -> None:
        for tex, expected in [
            (r"\mathbb{N}", "Nat"),
            (r"\mathbb{Z}", "Int"),
            (r"\mathbb{Q}", "Rat"),
            (r"\mathbb{R}", "Real"),
        ]:
            with self.subTest(tex=tex):
                conv, diags = self.conv(tex)
                self.assertEqual(conv, expected)
                self.assertEqual(diags, [])

    def test_blackboard_complex_rejected(self) -> None:
        conv, diags = self.conv(r"\mathbb{C}")
        self.assertIsNone(conv)
        self.assertEqual([d.code for d in diags], ["UNSUPPORTED_TEX_MACRO"])

    def test_sqrt_and_det_functions(self) -> None:
        self.assertEqual(self.conv(r"\sqrt{2}")[0], "sqrt(2)")
        self.assertEqual(self.conv(r"\det(M)")[0], "det(M)")

    def test_bare_sqrt_requires_argument(self) -> None:
        conv, diags = self.conv(r"\sqrt")
        self.assertIsNone(conv)
        self.assertEqual([d.code for d in diags], ["TEX_FUNC_ARGUMENT_MISSING"])

    def test_mathrm_domain_and_operator_names(self) -> None:
        self.assertEqual(self.conv(r"\mathrm{Nat}")[0], "Nat")
        self.assertEqual(self.conv(r"\operatorname{tr}(A)")[0], "trace(A)")

    def test_mathrm_unknown_word_rejected(self) -> None:
        conv, diags = self.conv(r"\mathrm{Foo}")
        self.assertIsNone(conv)
        self.assertEqual([d.code for d in diags], ["UNSUPPORTED_TEX_MACRO"])

    def test_implication_macros_rejected(self) -> None:
        for tex in [r"P \to Q", r"P \Rightarrow Q", r"P \iff Q"]:
            with self.subTest(tex=tex):
                conv, diags = self.conv(tex)
                self.assertIsNone(conv)
                self.assertEqual([d.code for d in diags], ["UNSUPPORTED_PROPOSITION_FORM"])

    def test_sum_in_proof_line_rejected(self) -> None:
        conv, diags = self.conv(r"\sum_{i=1}^{n} i")
        self.assertIsNone(conv)
        self.assertEqual([d.code for d in diags], ["UNSUPPORTED_TEX_MACRO"])

    def test_unknown_macro_rejected(self) -> None:
        conv, diags = self.conv(r"\foo{x}")
        self.assertIsNone(conv)
        self.assertEqual([d.code for d in diags], ["UNSUPPORTED_TEX_MACRO"])

    def test_unclosed_top_level_brace_rejected(self) -> None:
        conv, diags = self.conv("{a + b")
        self.assertIsNone(conv)
        self.assertEqual([d.code for d in diags], ["UNBALANCED_BRACES"])
        self.assertEqual(diags[0].span.col, 1)

    def test_stray_closing_brace_rejected(self) -> None:
        conv, diags = self.conv("a + b}")
        self.assertIsNone(conv)
        self.assertEqual([d.code for d in diags], ["UNBALANCED_BRACES"])

    def test_subscript_forms(self) -> None:
        self.assertEqual(self.conv("x_{11} + x_1")[0], "x_11 + x_1")
        for tex in ["x_{a-b}", "x_+"]:
            with self.subTest(tex=tex):
                conv, diags = self.conv(tex)
                self.assertIsNone(conv)
                self.assertEqual([d.code for d in diags], ["UNSUPPORTED_SUBSCRIPT"])

    def test_quantifier_with_explicit_domains(self) -> None:
        self.assertEqual(
            self.conv(r"\forall x \in \mathbb{R}, 0 < x")[0], "forall(x, Real, 0 < x)"
        )
        self.assertEqual(self.conv(r"\forall x : Nat, 0 < x")[0], "forall(x, Nat, 0 < x)")

    def test_quantifier_without_domain_ambiguous(self) -> None:
        conv, diags = self.conv(r"\forall x, 0 < x")
        self.assertIsNone(conv)
        self.assertEqual([d.code for d in diags], ["AMBIGUOUS_TEX"])

    def test_exponent_forms(self) -> None:
        self.assertEqual(self.conv(r"a^{2} + (b)")[0], "a**(2) + (b)")
        self.assertEqual(self.conv("a^2")[0], "a^2")

    def test_layout_macros_dropped(self) -> None:
        conv, diags = self.conv(r"\displaystyle \left( a \quad + \, b \right)")
        self.assertEqual(conv, " ( a  +  b )")
        self.assertEqual(diags, [])


class TestLineDiscourseConversion(unittest.TestCase):
    """Line-preserving conversion of a `proof` body into controlled discourse."""

    def test_line_slots_preserved(self) -> None:
        body = "Have h: 0 <= a.\n% comment\n   \nBy theorem sq_nonneg(x).\n"
        text, diags = tex_proof_to_discourse(body, "t.tex", 1)
        lines = text.splitlines()
        self.assertEqual(len(lines), 4)
        self.assertEqual(lines[0], "Have h: 0 <= a.")
        self.assertEqual(lines[1], "")
        self.assertEqual(lines[2], "")
        self.assertEqual(lines[3], "By theorem sq_nonneg(x).")
        self.assertEqual(diags, [])

    def test_failed_line_uses_empty_slot_and_offsets(self) -> None:
        body = "ok\n\\to\nbad\n"
        text, diags = tex_proof_to_discourse(body, "t.tex", 10)
        self.assertEqual(text.splitlines(), ["ok", "", "bad"])
        self.assertEqual(diag_codes(diags), [("UNSUPPORTED_PROPOSITION_FORM", 11)])

    def test_numeric_product_requires_unambiguous_declared_names(self) -> None:
        proof = "Have h: 2xy = 2*x*y."
        text, diags = tex_proof_to_discourse(proof, scalar_variables=frozenset({"x", "y"}))
        self.assertEqual((text, diags), ("Have h: 2*x*y = 2*x*y.", []))
        for variables in (frozenset({"x"}), frozenset({"x", "y", "xy"})):
            with self.subTest(variables=variables):
                self.assertEqual(tex_proof_to_discourse(proof, scalar_variables=variables), (proof, []))

    def test_product_expansion_preserves_valid_numeric_tokens_and_proof_names(self) -> None:
        proof = "Have h2x: 0xff = 2e3."
        variables = frozenset({"xff", "e3", "x"})
        self.assertEqual(tex_proof_to_discourse(proof, scalar_variables=variables), (proof, []))

    def test_commented_begin_is_inert_for_locator(self) -> None:
        env, diags = _locate_proof_env("% \\begin{proof}\nHello\n", "t.tex")
        self.assertIsNone(env)
        self.assertEqual(diags, [])


class TestLocator(unittest.TestCase):
    """Structural location of the single proof environment."""

    def test_statement_only_has_no_environment(self) -> None:
        env, diags = _locate_proof_env("Theorem foo:\nLet x in Real.\n", "t.tex")
        self.assertIsNone(env)
        self.assertEqual(diags, [])

    def test_single_environment_offsets(self) -> None:
        src = (
            "\\begin{theorem} foo \\end{theorem}\n"
            "\\begin{proof}\n"
            "Have h: 0 <= a^2.\n"
            "\\end{proof}"
        )
        env, diags = _locate_proof_env(src, "t.tex")
        self.assertEqual(diags, [])
        self.assertIsNotNone(env)
        assert env is not None
        self.assertEqual(env.text, "\nHave h: 0 <= a^2.\n")
        self.assertEqual(env.body_line_base, 2)
        self.assertEqual(
            src[env.span_start : env.span_end],
            "\\begin{proof}\nHave h: 0 <= a^2.\n\\end{proof}",
        )

    def test_multiple_begins_rejected(self) -> None:
        src = "\\begin{proof}\nx\n\\end{proof}\n\\begin{proof}\ny\n\\end{proof}"
        env, diags = _locate_proof_env(src, "t.tex")
        self.assertIsNone(env)
        self.assertEqual(diag_codes(diags), [("TEX_ENV_STRUCTURE_ERROR", 4)])

    def test_unclosed_environment_rejected(self) -> None:
        src = "\\begin{theorem} x = x \\end{theorem}\n\\begin{proof}\nGoal: x = x.\n"
        env, diags = _locate_proof_env(src, "t.tex")
        self.assertIsNone(env)
        self.assertEqual(diag_codes(diags), [("TEX_ENV_STRUCTURE_ERROR", 2)])

    def test_stray_end_rejected(self) -> None:
        env, diags = _locate_proof_env("Hello\n\\end{proof}\n", "t.tex")
        self.assertIsNone(env)
        self.assertEqual(diag_codes(diags), [("TEX_ENV_STRUCTURE_ERROR", 2)])

    def test_end_before_begin_rejected(self) -> None:
        env, diags = _locate_proof_env("\\end{proof}\n\\begin{proof}\nx\n\\end{proof}", "t.tex")
        self.assertIsNone(env)
        self.assertEqual(diag_codes(diags), [("TEX_ENV_STRUCTURE_ERROR", 1)])

    def test_extra_end_rejected(self) -> None:
        src = (
            "\\begin{theorem} x = x \\end{theorem}\n"
            "\\begin{proof}\n"
            "Goal: x = x.\n"
            "QED.\n"
            "\\end{proof}\n"
            "\\end{proof}"
        )
        env, diags = _locate_proof_env(src, "t.tex")
        self.assertIsNone(env)
        self.assertEqual(diag_codes(diags), [("TEX_ENV_STRUCTURE_ERROR", 6)])

    def test_titled_environment_rejected(self) -> None:
        src = (
            "\\begin{theorem} x = x \\end{theorem}\n"
            "\\begin{proof}[My proof]\n"
            "Goal: x = x.\n"
            "\\end{proof}"
        )
        env, diags = _locate_proof_env(src, "t.tex")
        self.assertIsNone(env)
        self.assertEqual(diag_codes(diags), [("UNSUPPORTED_TEX_ENV", 2)])

    def test_nested_environment_rejected(self) -> None:
        src = "\\begin{theorem}\n\\begin{proof}\nx\n\\end{proof}\n\\end{theorem}"
        env, diags = _locate_proof_env(src, "t.tex")
        self.assertIsNone(env)
        self.assertEqual(diag_codes(diags), [("TEX_ENV_STRUCTURE_ERROR", 1)])

    def test_two_theorem_environments_ambiguous(self) -> None:
        src = (
            "\\begin{theorem} a = a \\end{theorem}\n"
            "\\begin{lemma} b = b \\end{lemma}\n"
            "\\begin{proof}\n"
            "Goal: a = a.\n"
            "\\end{proof}"
        )
        env, diags = _locate_proof_env(src, "t.tex")
        self.assertIsNone(env)
        self.assertEqual(diag_codes(diags), [("AMBIGUOUS_TEX", 2)])


AM_GM_THM = (
    "\\begin{theorem}[bench_b_tex]\n"
    "\\forall a, b \\in \\mathbb{R}, 2ab \\le a^2 + b^2\n"
    "\\end{theorem}\n"
)
AM_GM_STEPS = (
    "By theorem sq_nonneg(a - b), h1: 0 <= (a - b)^2.\n"
    "Have h2: (a - b)^2 = a^2 - 2*a*b + b^2.\n"
    "Since h1, h2, h3: 0 <= a^2 - 2*a*b + b^2.\n"
    "Since h3, h4: 2*a*b <= a^2 + b^2.\n"
    "QED.\n"
)
CASES_THM = "\\begin{theorem}[cases_tex]\n\\forall x \\in \\mathbb{Z}, x >= 0 \\lor x < 0\n\\end{theorem}\n"
CASES_BODY = (
    "Goal: x >= 0 or x < 0.\n"
    "Consider two cases: x >= 0.\n"
    "Case 1 (h_pos):\n"
    "Therefore h1: x >= 0 or x < 0.\n"
    "Case 2 (h_neg):\n"
    "Therefore h2: x >= 0 or x < 0.\n"
    "QED.\n"
)
IND_THM = "\\begin{theorem}[ind_nat_nonneg_tex]\n\\forall n \\in \\mathbb{N}, n + 0 = n\n\\end{theorem}\n"
IND_BODY = (
    "Goal: n + 0 = n.\n"
    "By induction on n:\n"
    "Base case: 0 + 0 = 0.\n"
    "Inductive step (k, ih): (k + 1) + 0 = k + 1.\n"
    "QED.\n"
)


class TestStatementWithProof(unittest.TestCase):
    """P1: theorem environment plus `proof` environment."""

    def parse(self, src: str):
        return TexParser(src, "am.tex").parse()

    def test_merge_fields(self) -> None:
        res = self.parse(AM_GM_THM + "\\begin{proof}\n" + AM_GM_STEPS + "\\end{proof}")
        self.assertEqual(res.diagnostics, [])
        thm = res.theorem
        self.assertIsNotNone(thm)
        assert thm is not None
        self.assertEqual(thm.name, "bench_b_tex")
        self.assertEqual(
            [(b.name, str(b.ty)) for b in thm.binders], [("a", "Real"), ("b", "Real")]
        )
        self.assertEqual(thm.frontend, "tex")
        self.assertEqual(len(thm.steps), 4)
        self.assertEqual([s.span.line for s in thm.steps], [5, 6, 7, 8])

    def test_statement_body_is_theorem_fragment(self) -> None:
        res = self.parse(AM_GM_THM + "\\begin{proof}\n" + AM_GM_STEPS + "\\end{proof}")
        self.assertIn("\\forall a, b", res.statement_body)

    def test_theorem_binders_resolve_proof_products(self) -> None:
        res = self.parse(r"""\begin{theorem}[product_order]
\forall x, y \in \mathbb{Z}, 3xy = y \cdot x \cdot 3
\end{theorem}
\begin{proof}
Have h: 3xy = y*x*3.
QED.
\end{proof}""")
        self.assertIsNotNone(res.theorem, res.diagnostics)
        self.assertEqual(res.diagnostics, [])

    def test_theorem_line_in_proof_conflicts(self) -> None:
        src = AM_GM_THM + "\\begin{proof}\nTheorem bench_b_tex:\n" + AM_GM_STEPS + "\\end{proof}"
        res = self.parse(src)
        self.assertIsNone(res.theorem)
        self.assertEqual(diag_codes(res.diagnostics), [("TEX_PROOF_STATEMENT_CONFLICT", 5)])

    def test_assume_line_in_proof_conflicts(self) -> None:
        src = AM_GM_THM + "\\begin{proof}\nAssume h: 0 < a.\n" + AM_GM_STEPS + "\\end{proof}"
        res = self.parse(src)
        self.assertIsNone(res.theorem)
        self.assertEqual(diag_codes(res.diagnostics), [("TEX_PROOF_STATEMENT_CONFLICT", 5)])

    def test_single_goal_restatement_allowed(self) -> None:
        src = AM_GM_THM + "\\begin{proof}\nGoal: 2*a*b <= a^2 + b^2.\n" + AM_GM_STEPS + "\\end{proof}"
        res = self.parse(src)
        self.assertEqual(res.diagnostics, [])
        thm = res.theorem
        self.assertIsNotNone(thm)
        assert thm is not None
        self.assertEqual(thm.name, "bench_b_tex")
        self.assertEqual([s.span.line for s in thm.steps], [6, 7, 8, 9])

    def test_two_goal_lines_rejected(self) -> None:
        src = (
            AM_GM_THM
            + "\\begin{proof}\nGoal: 2*a*b <= a^2 + b^2.\nGoal: 2*a*b <= a^2 + b^2.\n"
            + AM_GM_STEPS
            + "\\end{proof}"
        )
        res = self.parse(src)
        self.assertIsNone(res.theorem)
        self.assertEqual(diag_codes(res.diagnostics), [("TEX_PROOF_STATEMENT_CONFLICT", 4)])

    def test_goal_mismatch_rejected(self) -> None:
        src = AM_GM_THM + "\\begin{proof}\nGoal: a^2 + b^2 = 2*a*b.\n" + AM_GM_STEPS + "\\end{proof}"
        res = self.parse(src)
        self.assertIsNone(res.theorem)
        self.assertEqual(diag_codes(res.diagnostics), [("TEX_PROOF_GOAL_MISMATCH", 9)])

    def test_empty_body_missing_conclusion(self) -> None:
        src = "\\begin{theorem}[void_tex]\n\\forall x \\in \\mathbb{R}, x = x\n\\end{theorem}\n\\begin{proof}\nQED.\n\\end{proof}"
        res = self.parse(src)
        self.assertIsNone(res.theorem)
        self.assertEqual(diag_codes(res.diagnostics), [("MISSING_CONCLUSION", 4)])

    def test_unreadable_line_voids_whole_proof(self) -> None:
        src = AM_GM_THM + "\\begin{proof}\nHave h: 0 <= (a - b) \\to b.\n" + AM_GM_STEPS + "\\end{proof}"
        res = self.parse(src)
        self.assertIsNone(res.theorem)
        self.assertEqual(diag_codes(res.diagnostics), [("UNSUPPORTED_PROPOSITION_FORM", 5)])

    def test_prose_line_unrecognized_discourse(self) -> None:
        src = (
            AM_GM_THM
            + "\\begin{proof}\nThis proof is obvious to everyone who has ever lived.\n"
            + AM_GM_STEPS
            + "\\end{proof}"
        )
        res = self.parse(src)
        self.assertIsNone(res.theorem)
        self.assertEqual(diag_codes(res.diagnostics), [("UNRECOGNIZED_DISCOURSE", 5)])

    def test_case_split_span_remap(self) -> None:
        res = self.parse(CASES_THM + "\\begin{proof}\n" + CASES_BODY + "\\end{proof}")
        thm = res.theorem
        self.assertIsNotNone(thm)
        assert thm is not None
        splits = [s for s in thm.steps if isinstance(s, CaseSplitStepAST)]
        self.assertEqual(len(splits), 1)
        split = splits[0]
        # `Consider two cases` is source line 6; branch conclusions are lines 8 and 10.
        self.assertEqual(split.span.line, 6)
        self.assertEqual(split.then_steps[0].span.line, 8)
        self.assertEqual(split.else_steps[0].span.line, 10)

    def test_induction_span_remap(self) -> None:
        res = self.parse(IND_THM + "\\begin{proof}\n" + IND_BODY + "\\end{proof}")
        thm = res.theorem
        self.assertIsNotNone(thm)
        assert thm is not None
        inductions = [s for s in thm.steps if isinstance(s, InductionStepAST)]
        self.assertEqual(len(inductions), 1)
        induction = inductions[0]
        # `By induction on n` is source line 6; base line 7; inductive step line 8.
        self.assertEqual(induction.span.line, 6)
        self.assertEqual(induction.base_steps[0].span.line, 7)
        self.assertEqual(induction.step_steps[0].span.line, 8)


P2_DOC = (
    "\\begin{proof}\n"
    "Theorem bench_p2_tex:\n"
    "Let a, b in Real.\n"
    "Goal: 2*a*b <= a^2 + b^2.\n"
    "By theorem sq_nonneg(a - b), h1: 0 <= (a - b)^2.\n"
    "Have h2: (a - b)^2 = a^2 - 2*a*b + b^2.\n"
    "Since h1, h2, h3: 0 <= a^2 - 2*a*b + b^2.\n"
    "Since h3, h4: 2*a*b <= a^2 + b^2.\n"
    "QED.\n"
    "\\end{proof}"
)
P2_DOC_NO_NAME = (
    "\\begin{proof}\n"
    "Let a, b in Real.\n"
    "Goal: 2*a*b <= a^2 + b^2.\n"
    "By theorem sq_nonneg(a - b), h1: 0 <= (a - b)^2.\n"
    "Have h2: (a - b)^2 = a^2 - 2*a*b + b^2.\n"
    "Since h1, h2, h3: 0 <= a^2 - 2*a*b + b^2.\n"
    "Since h3, h4: 2*a*b <= a^2 + b^2.\n"
    "QED.\n"
    "\\end{proof}"
)
P1_AM_GM = AM_GM_THM + "\\begin{proof}\n" + AM_GM_STEPS + "\\end{proof}"
P1_IND_SRC = IND_THM + "\\begin{proof}\n" + IND_BODY + "\\end{proof}"
P1_CASES_SRC = CASES_THM + "\\begin{proof}\n" + CASES_BODY + "\\end{proof}"
STMT_ONLY_BENCH_P2 = (
    "\\begin{theorem}[bench_p2_tex]\n"
    "\\forall a, b \\in \\mathbb{R}, 2ab \\le a^2 + b^2\n"
    "\\end{theorem}\n"
)
DISC_EQUIV_AM_GM = (
    "Theorem bench_b_tex:\n"
    "Let a, b in Real.\n"
    "Goal: 2*a*b <= a^2 + b^2.\n"
    "By theorem sq_nonneg(a - b), h1: 0 <= (a - b)^2.\n"
    "Have h2: (a - b)^2 = a^2 - 2*a*b + b^2.\n"
    "Since h1, h2, h3: 0 <= a^2 - 2*a*b + b^2.\n"
    "Since h3, h4: 2*a*b <= a^2 + b^2.\n"
    "QED.\n"
)


class TestProofDocument(unittest.TestCase):
    """P2: `proof`-environment-only document."""

    def parse(self, src: str, name: str = "doc.tex"):
        return TexParser(src, name).parse()

    def test_full_document(self) -> None:
        res = self.parse(P2_DOC)
        self.assertEqual(res.diagnostics, [])
        thm = res.theorem
        self.assertIsNotNone(thm)
        assert thm is not None
        self.assertEqual(thm.name, "bench_p2_tex")
        self.assertEqual(
            [(b.name, str(b.ty)) for b in thm.binders], [("a", "Real"), ("b", "Real")]
        )
        self.assertEqual(thm.frontend, "tex")
        self.assertEqual([s.span.line for s in thm.steps], [5, 6, 7, 8])

    def test_default_name_without_theorem_line(self) -> None:
        res = self.parse(P2_DOC_NO_NAME)
        thm = res.theorem
        self.assertIsNotNone(thm)
        assert thm is not None
        self.assertEqual(thm.name, "tex_theorem")

    def test_missing_conclusion_remapped(self) -> None:
        res = self.parse("\\begin{proof}\nLet a, b in Real.\n\\end{proof}")
        self.assertIsNone(res.theorem)
        self.assertEqual(diag_codes(res.diagnostics), [("MISSING_CONCLUSION", 1)])

    def test_failed_conversion_line_voids_document(self) -> None:
        src = (
            "\\begin{proof}\n"
            "Theorem bad_tex:\n"
            "Let a in Real.\n"
            "Goal: a = a.\n"
            "Have h: a \\to b.\n"
            "QED.\n"
            "\\end{proof}"
        )
        res = self.parse(src)
        self.assertIsNone(res.theorem)
        self.assertEqual(diag_codes(res.diagnostics), [("UNSUPPORTED_PROPOSITION_FORM", 5)])


class TestEndToEnd(unittest.TestCase):
    """Kernel-verified end-to-end compilation of both proof shapes.

    These sources were each verified PROVED by the actual Lean 4 kernel
    through the real pipeline (`compile_and_verify(..., verify=True)`),
    with a clean transitive axiom audit.
    """

    @classmethod
    def setUpClass(cls) -> None:
        cls.compiler = MorphCompiler(REPO_ROOT)

    def assert_proved(self, res, name: str) -> None:
        self.assertEqual(
            res.status,
            ProofStatus.PROVED,
            msg=f"diagnostics: {[d.to_dict() for d in res.diagnostics]}\nLean:\n{res.lean_code}",
        )
        self.assertEqual(res.theorem_name, name)
        self.assertIsNotNone(res.axiom_audit)
        assert res.axiom_audit is not None
        self.assertTrue(res.axiom_audit.clean)
        self.assertEqual(res.axiom_audit.forbidden_axioms, [])
        self.assertEqual(res.axiom_audit.forbidden_tokens, [])

    def test_p1_am_gm_kernel_verified(self) -> None:
        res = self.compiler.compile_and_verify(
            proof_source=P1_AM_GM, proof_frontend="tex", proof_filename="bench_b_tex.tex", verify=True
        )
        self.assert_proved(res, "bench_b_tex")

    def test_p2_document_kernel_verified(self) -> None:
        res = self.compiler.compile_and_verify(
            proof_source=P2_DOC, proof_frontend="tex", proof_filename="bench_p2_tex.tex", verify=True
        )
        self.assert_proved(res, "bench_p2_tex")

    def test_p1_induction_kernel_verified(self) -> None:
        res = self.compiler.compile_and_verify(
            proof_source=P1_IND_SRC, proof_frontend="tex", proof_filename="ind_nat_nonneg_tex.tex", verify=True
        )
        self.assert_proved(res, "ind_nat_nonneg_tex")

    def test_p1_case_split_kernel_verified(self) -> None:
        res = self.compiler.compile_and_verify(
            proof_source=P1_CASES_SRC, proof_frontend="tex", proof_filename="cases_tex.tex", verify=True
        )
        self.assert_proved(res, "cases_tex")

    def test_statement_and_proof_in_separate_files(self) -> None:
        res = self.compiler.compile_and_verify(
            proof_source=P2_DOC,
            proof_frontend="tex",
            proof_filename="bench_p2_tex.tex",
            statement_source=STMT_ONLY_BENCH_P2,
            statement_frontend="tex",
            statement_filename="bench_p2_tex_statement.tex",
            verify=True,
        )
        self.assert_proved(res, "bench_p2_tex")
        self.assertIsNotNone(res.statement_check)
        assert res.statement_check is not None
        self.assertTrue(res.statement_check.preserved)

    def test_transducer_certificate_matches_discourse_frontend(self) -> None:
        disc_res = self.compiler.compile_and_verify(
            proof_source=DISC_EQUIV_AM_GM, proof_frontend="discourse", verify=False
        )
        self.assertIsNotNone(disc_res.frontend_cert)
        assert disc_res.frontend_cert is not None

        tex_parse = parse_tex_statement(P1_AM_GM, filename="bench_b_tex.tex")
        self.assertIsNotNone(tex_parse.theorem)
        assert tex_parse.theorem is not None
        ir = lower_ast_to_ir(tex_parse.theorem)
        cert = build_frontend_transducer_certificate(P1_AM_GM, tex_parse.theorem, ir)
        self.assertTrue(cert.transducer_preserves_statement)
        self.assertEqual(cert.ast_debruijn_hash, disc_res.frontend_cert.ir_debruijn_hash)


if __name__ == "__main__":
    unittest.main()
