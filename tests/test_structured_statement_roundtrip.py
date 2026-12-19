"""Exact statement transport and fail-closed Python assumption regressions."""

from dataclasses import replace
import os
from pathlib import Path
import unittest

from src.morph.ast_nodes import Compare, LeanExprSyntaxNode, Quantifier, _subst_lean_expr_syntax
from src.morph.backend.lean_emitter import emit_lean
from src.morph.diagnostics import ProofStatus
from src.morph.pipeline import MorphCompiler
from src.morph.ir import ProofIR
from src.morph.passes.theorem_registry import TheoremRegistry
from src.morph.reverse.expression_decoder import (
    LeanExprDecoder,
    decode_lean_declaration,
    decode_structured_lean_statement,
)
from src.morph.reverse.lean_environment import extract_declarations


ROOT = Path(__file__).resolve().parents[1]


class TestPythonAssumptionScope(unittest.TestCase):
    def test_nested_mixed_terminal_assumptions(self):
        result = MorphCompiler(ROOT, profile="lean-core").compile_and_verify(
            proof_source=(
                "def nested(p: Prop, q: Prop) -> Prop:\n"
                "    if p:\n"
                "        with assume(q) as hq:\n"
                "            return hq\n"
            ),
            proof_frontend="python",
            statement_source=r"\forall p, q : Prop, p \implies (q \implies q)",
            verify=True,
        )
        self.assertEqual(result.status, ProofStatus.PROVED, result.diagnostics)
        self.assertTrue(result.statement_check.equivalence_certified)

    def test_conditional_scope_cannot_escape_or_rewrite_a_prior_proof(self):
        compiler = MorphCompiler(ROOT, profile="lean-core")
        cases = (
            ("    if p:\n        return p\n    return q\n", "NONTERMINAL_ASSUMPTION"),
            ("    with assume(p) as hp:\n        h = have(p, using=[hp])\n    return h\n",
             "NONTERMINAL_ASSUMPTION"),
            ("    h = have(p)\n    if p:\n        return h\n", "NONTERMINAL_ASSUMPTION"),
            ("    h = have(p)\n    assume(p)\n    return h\n", "LATE_ASSUMPTION"),
            ("    return p\n    return q\n", "NONTERMINAL_RETURN"),
        )
        for body, diagnostic in cases:
            with self.subTest(body=body):
                result = compiler.compile_and_verify(
                    proof_source="def scope(p: Prop, q: Prop) -> Prop:\n" + body,
                    proof_frontend="python", verify=False,
                )
                self.assertIn(diagnostic, {entry.code for entry in result.diagnostics})
                self.assertIsNone(result.ir)

    def test_generated_hypothesis_name_does_not_capture_parameter(self):
        result = MorphCompiler(ROOT, profile="lean-core").compile_and_verify(
            proof_source="def hygiene(h_asm_1: Prop) -> Prop:\n    if h_asm_1:\n        return h_asm_1\n",
            proof_frontend="python", verify=False,
        )
        self.assertIsNotNone(result.ir, result.diagnostics)
        self.assertNotEqual(result.ir.assumptions[0].name, "h_asm_1")

    def test_direct_assumption_return_emits_exact_not_nlinarith(self):
        compiler = MorphCompiler(ROOT, profile="lean-core")
        for src, expected_tac in [
            ("def subject(p: Prop, q: Prop) -> Prop:\n    with assume(p) as hp:\n        with assume(q) as hq:\n            return hp\n", "exact hp"),
            ("def subject(p: Prop) -> Prop:\n    with assume(p and True) as h:\n        return h\n", "exact h"),
        ]:
            result = compiler.compile_and_verify(proof_source=src, proof_frontend="python", verify=True)
            self.assertEqual(result.status.value, "PROVED", result.diagnostics)
            self.assertIn(expected_tac, result.lean_code)
            self.assertNotIn("nlinarith", result.lean_code)


class TestStructuredStatementTransport(unittest.TestCase):
    def check_transport(self, workspace, profile, source, names):
        registry = TheoremRegistry(workspace, profile=profile)
        originals = extract_declarations(names, workspace, profile=profile, lean_source=source)
        comparisons = []
        code = source
        for index, original in enumerate(originals):
            self.assertTrue(original.ok, original.error)
            term = decode_structured_lean_statement(original)
            name = f"roundtrip_{index}"
            alias = f"signature_{index}"
            emitted = emit_lean(
                ProofIR(theorem_name=name, binders=[], assumptions=[], conclusion=term), registry,
                verified_proof_term=f"@{original.name}", statement_alias_name=alias,
            )
            # Keep the complete imports at the front of the separate Lean run.
            code += "\n" + emitted.code
            comparisons.append((original.name, f"MorphGenerated.{alias}"))
        emitted_names = [f"MorphGenerated.roundtrip_{i}" for i in range(len(names))]
        checked = extract_declarations(
            emitted_names, workspace, profile=profile, lean_source=code,
            compare_type_value_pairs=comparisons,
        )
        self.assertEqual(len(checked), len(names))
        for item, (name, alias) in zip(checked, comparisons):
            self.assertTrue(item.ok, item.error)
            self.assertTrue(item.clean_axioms)
            self.assertTrue(item.type_comparisons[f"{name}|{alias}"]["definitional_equal"])
        return originals, code

    def test_dependent_types_implicit_applications_and_projections(self):
        source = """namespace Transport
theorem scoped_witness (p : Prop) (h : p) : ∃ h' : p, h' = h := ⟨h, rfl⟩
theorem higher {α : Type u} {β : α → Type v} (f : {a : α} → β a)
    (x : Sigma β) : @f x.1 = @f x.1 := rfl
theorem refined (n : {n : Nat // n = n}) : n.val = n.val := rfl
end Transport"""
        originals, code = self.check_transport(
            ROOT, "lean-core", source, ["Transport.scoped_witness", "Transport.higher", "Transport.refined"],
        )
        bad_type = {"k": "bvar", "i": 2}
        with self.assertRaisesRegex(ValueError, "out-of-scope"):
            decode_structured_lean_statement(replace(originals[0], type_expr=bad_type))
        checked, = extract_declarations(
            ["MorphGenerated.roundtrip_1"], ROOT, profile="lean-core", lean_source=code,
            compare_type_value_pairs=[("Transport.higher", "MorphGenerated.signature_2")],
        )
        self.assertTrue(checked.ok, checked.error)
        self.assertFalse(checked.type_comparisons["Transport.higher|MorphGenerated.signature_2"]["definitional_equal"])

    @unittest.skipUnless(os.environ.get("MORPH_LEAN_WORKSPACE"), "requires pinned Mathlib")
    def test_topology_and_linear_algebra_keep_explicit_arguments(self):
        workspace = Path(os.environ["MORPH_LEAN_WORKSPACE"])
        source = """import Mathlib.Order.Filter.Defs
import Mathlib.Algebra.Module.LinearMap.Basic
namespace Transport
theorem filters {α : Type} (l m : Filter α) (f : α → α) (h : Filter.Tendsto f l m) :
    Filter.Tendsto f l m := h
theorem filters_reversed {α : Type} (l m : Filter α) (f : α → α) (h : Filter.Tendsto f m l) :
    Filter.Tendsto f m l := h
theorem maps {R M : Type} [Semiring R] [AddCommMonoid M] [Module R M]
    (f g : M →ₗ[R] M) (x : M) : (f.comp g) x = f (g x) := rfl
end Transport"""
        originals, _ = self.check_transport(
            workspace, "lean-mathlib", source, ["Transport.filters", "Transport.maps"],
        )
        decoded = decode_lean_declaration(originals[0])
        self.assertIn("Filter.Tendsto", decoded.structured_syntax_terms)
        self.assertFalse(decoded.cert_fragment_supported)
        pair = ("Transport.filters", "Transport.filters_reversed")
        checked, = extract_declarations(
            [pair[0]], workspace, profile="lean-mathlib", lean_source=source, compare_type_pairs=[pair],
        )
        self.assertTrue(checked.ok, checked.error)
        self.assertFalse(checked.type_comparisons["|".join(pair)]["definitional_equal"])

    def test_nested_shadowing_preserves_both_de_bruijn_slots(self):
        decoder = LeanExprDecoder()

        def forall(body):
            return {"k": "forall", "n": "x", "bi": "default", "dom": {"k": "const", "n": "Nat"}, "body": body}

        equality = {"k": "app", "fn": {"k": "const", "n": "Eq"}, "args": [
            {"k": "const", "n": "Nat"}, {"k": "bvar", "i": 1}, {"k": "bvar", "i": 0},
        ]}
        first = decoder.decode_prop(forall(forall(equality)), [])
        self.assertIsInstance(first, Quantifier)
        second = first.body
        self.assertIsInstance(second, Quantifier)
        self.assertNotEqual(first.var, second.var)
        self.assertIsInstance(second.body, Compare)
        self.assertEqual(second.body.left.name, first.var)
        self.assertEqual(second.body.right.name, second.var)

    def test_free_renaming_does_not_capture_lambda_or_let_locals(self):
        outer = LeanExprSyntaxNode("local", local_id="x")
        bound = LeanExprSyntaxNode("local", local_id="y")
        app = LeanExprSyntaxNode("app", children=(bound, outer))
        for binder, prefix in (("lam", (outer,)), ("let", (outer, outer))):
            term = LeanExprSyntaxNode(binder, name="y", children=(*prefix, app))
            renamed = _subst_lean_expr_syntax(term, {"x": "y"})
            self.assertEqual(renamed.name, "y_1")
            self.assertEqual(renamed.children[0].local_id, "y")
            self.assertEqual([child.local_id for child in renamed.children[-1].children], ["y_1", "y"])
            self.assertEqual(LeanExprSyntaxNode.from_dict(renamed.to_dict()), renamed)
        unsafe = LeanExprSyntaxNode("sort", levels=("0)\naxiom fake : False",))
        with self.assertRaisesRegex(ValueError, "universe"):
            LeanExprSyntaxNode.from_dict(unsafe.to_dict())
