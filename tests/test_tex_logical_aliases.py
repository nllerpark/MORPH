"""TeX logical aliases preserve proof propositions and rejection boundaries."""
from __future__ import annotations

import ast
import unittest

from src.morph.ast_nodes import HaveStepAST, LogicOp
from src.morph.frontends.tex_frontend import TexParser, _tex_convert_fragment


class TestTeXLogicalAliases(unittest.TestCase):
    def convert(self, text):
        return _tex_convert_fragment(text, "aliases.tex", 7)

    def test_nested_aliases_preserve_boolean_structure(self):
        established, old_diags = self.convert(r"(P \wedge Q) \vee \neg R")
        aliases, new_diags = self.convert(r"(P \land Q) \lor \neg R")
        self.assertEqual(old_diags, [])
        self.assertEqual(new_diags, [])
        self.assertIsNotNone(established)
        self.assertIsNotNone(aliases)
        self.assertEqual(
            ast.dump(ast.parse(aliases, mode="eval"), include_attributes=False),
            ast.dump(ast.parse(established, mode="eval"), include_attributes=False),
        )
        expr = ast.parse(aliases, mode="eval").body
        self.assertIsInstance(expr.op, ast.Or)
        self.assertIsInstance(expr.values[0].op, ast.And)

    def test_complete_proof_aliases_preserve_statement_and_step(self):
        cases = [
            ("and", r"(P \land Q) \to (Q \land P)", r"Q \wedge P", r"Q \land P"),
            ("or", r"P \to (P \lor Q)", r"P \vee Q", r"P \lor Q"),
        ]
        for expected_op, statement, established, alias in cases:
            with self.subTest(op=expected_op):
                def parse(step):
                    source = (
                        "\\begin{theorem}[logical_alias]\n"
                        + r"\forall P, Q : \mathrm{Prop}, " + statement + "\n"
                        + "\\end{theorem}\n\\begin{proof}\nHave h: " + step
                        + ".\nQED.\n\\end{proof}\n"
                    )
                    parsed = TexParser(source, "aliases.tex").parse()
                    self.assertEqual(parsed.diagnostics, [])
                    self.assertIsNotNone(parsed.theorem)
                    return parsed.theorem

                before, after = parse(established), parse(alias)
                self.assertEqual(
                    before.to_statement_prop().to_dict(),
                    after.to_statement_prop().to_dict(),
                )
                self.assertEqual(len(after.steps), 1)
                self.assertIsInstance(after.steps[0], HaveStepAST)
                self.assertIsInstance(after.steps[0].prop, LogicOp)
                self.assertEqual(after.steps[0].prop.op, expected_op)
                self.assertEqual(
                    before.steps[0].prop.to_dict(), after.steps[0].prop.to_dict()
                )

    def test_macro_prefixes_are_not_accepted_as_aliases(self):
        for macro in (r"\landscape", r"\lorentz", r"\wedgewise", r"\veextra"):
            with self.subTest(macro=macro):
                converted, diags = self.convert("P " + macro + " Q")
                self.assertIsNone(converted)
                self.assertEqual([d.code for d in diags], ["UNSUPPORTED_TEX_MACRO"])
                self.assertEqual(diags[0].span.line, 7)

    def test_implication_remains_header_only_in_tex(self):
        parsed = TexParser(
            r"\forall P, Q : \mathrm{Prop}, P \to (P \lor Q)", "aliases.tex"
        ).parse()
        self.assertEqual(parsed.diagnostics, [])
        self.assertIsNotNone(parsed.theorem)
        self.assertEqual(len(parsed.theorem.assumptions), 1)
        self.assertEqual(parsed.theorem.conclusion.op, "or")
        for macro in (r"\to", r"\rightarrow", r"\Rightarrow", r"\implies"):
            with self.subTest(macro=macro):
                converted, diags = self.convert("P " + macro + " Q")
                self.assertIsNone(converted)
                self.assertEqual(
                    [d.code for d in diags], ["UNSUPPORTED_PROPOSITION_FORM"]
                )


if __name__ == "__main__":
    unittest.main()
