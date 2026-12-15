from __future__ import annotations

import unittest
from pathlib import Path

from src.morph.ast_nodes import Assumption, Binder, Compare, IdealSpanExpr, IntLit, LeanExprSyntax, LeanExprSyntaxNode, Quantifier, TypedMapApplicationExpr, Var
from src.morph.backend.lean_emitter import _LeanEmitter, emit_lean
from src.morph.env_config import PROFILE_MATHLIB
from src.morph.ir import ProofIR, TypeclassConstraint, TypedBinder
from src.morph.passes.theorem_registry import TheoremRegistry
from src.morph.reverse import kernel_certificate as kernel_certificate
from src.morph.reverse.expression_decoder import DecodedStatement, LeanExprDecoder, decode_lean_declaration
from src.morph.reverse.lean_environment import ExtractedDeclaration
from src.morph.reverse.reverse_pipeline import MorphReverseCompiler
from src.morph.types import SpaceType, UniverseType

REPO_ROOT = Path(__file__).resolve().parents[1]


def const(name: str, levels: list[dict] | None = None) -> dict:
    return {"k": "const", "n": name, "ls": levels or []}


def bvar(index: int) -> dict:
    return {"k": "bvar", "i": index}


def app(head: str, *args: dict) -> dict:
    return {"k": "app", "fn": const(head), "args": list(args)}


def forall(name: str, domain: dict, body: dict, binder_info: str = "default") -> dict:
    return {"k": "forall", "n": name, "bi": binder_info, "dom": domain, "body": body}


def generic_application_fixture(with_capture: bool = False) -> ExtractedDeclaration:
    args = [bvar(2), bvar(1), bvar(0)]
    if with_capture:
        nested = {
            "k": "lam",
            "n": "x",
            "bi": "default",
            "dom": bvar(2),
            "body": app("Fixture.combine", bvar(0), bvar(1)),
        }
        args.append(nested)
    lhs = app("Fixture.map", *args)
    proposition = app("Eq", bvar(2), lhs, bvar(0))
    type_expr = forall(
        "α",
        {"k": "sort", "level": {"k": "succ", "of": {"k": "zero"}}},
        forall(
            "inst",
            app("Fixture.Class", bvar(0)),
            forall("x", bvar(1), proposition),
            "instImplicit",
        ),
        "implicit",
    )
    return ExtractedDeclaration(
        name="Fixture.generic_application",
        kind="theorem",
        type_expr=type_expr,
        type_pp="",
        has_value=False,
        value_expr=None,
        clean_axioms=True,
        profile=PROFILE_MATHLIB,
    )


class TestGenericLeanExpressionReification(unittest.TestCase):
    def setUp(self) -> None:
        self.registry = TheoremRegistry(REPO_ROOT, profile=PROFILE_MATHLIB)

    def test_full_constant_application_and_dictionary_identity_survive_ir(self) -> None:
        decoded = decode_lean_declaration(generic_application_fixture())
        self.assertFalse(decoded.fully_decoded)
        self.assertIn("Fixture.map", decoded.opaque_terms)
        self.assertIn("Fixture.map", decoded.structured_syntax_terms)
        self.assertIn("UNINTERPRETED_LEAN_EXPR_OUTSIDE_SEMANTIC_MODEL", decoded.semantic_hazards)
        self.assertEqual(decoded.telescope_arguments, ["α", "_inst_1", "x"])
        self.assertIsInstance(decoded.conclusion, Compare)
        self.assertIsInstance(decoded.conclusion.left, LeanExprSyntax)
        expression = decoded.conclusion.left
        self.assertEqual(expression.local_dependencies, ("α", "_inst_1", "x"))
        self.assertEqual(expression.node.kind, "app")
        self.assertEqual(expression.node.children[0].name, "Fixture.map")
        self.assertEqual(len(expression.node.children), 4)

        ir = ProofIR(
            theorem_name="generic_application",
            binders=[
                TypedBinder("α", UniverseType("Type"), binder_info="implicit"),
                TypedBinder("x", SpaceType("α", "Type")),
            ],
            assumptions=[],
            conclusion=decoded.conclusion,
            typeclass_constraints=list(decoded.typeclass_constraints),
            telescope_order=list(decoded.telescope_arguments),
        )
        emitted = emit_lean(ir, self.registry)
        signature = next(line for line in emitted.code.splitlines() if line.startswith("theorem generic_application"))
        self.assertLess(signature.index("{α : Type}"), signature.index("[_inst_1"))
        self.assertLess(signature.index("[_inst_1"), signature.index("(x : α)"))
        self.assertIn("(@_root_.Fixture.map α _inst_1 x)", signature)

    def test_nested_binder_does_not_capture_outer_local(self) -> None:
        decoded = decode_lean_declaration(generic_application_fixture(with_capture=True))
        self.assertFalse(decoded.fully_decoded)
        self.assertIsInstance(decoded.conclusion, Compare)
        expression = decoded.conclusion.left
        self.assertIsInstance(expression, LeanExprSyntax)
        nested_lambda = expression.node.children[-1]
        self.assertEqual(nested_lambda.kind, "lam")
        self.assertNotEqual(nested_lambda.name, "x")
        self.assertEqual(expression.local_dependencies, ("α", "_inst_1", "x"))
        ir = ProofIR(
            theorem_name="generic_capture",
            binders=[
                TypedBinder("α", UniverseType("Type"), binder_info="implicit"),
                TypedBinder("x", SpaceType("α", "Type")),
            ],
            assumptions=[],
            conclusion=decoded.conclusion,
            typeclass_constraints=list(decoded.typeclass_constraints),
            telescope_order=list(decoded.telescope_arguments),
        )
        emitted = emit_lean(ir, self.registry)
        self.assertIn("Fixture.combine", emitted.code)
        self.assertIn("x_1 x", emitted.code)

    def test_numeric_hygienic_binder_is_renamed_to_a_valid_identifier(self) -> None:
        decoder = LeanExprDecoder()
        lam = {
            "k": "lam",
            "n": "11",
            "bi": "default",
            "dom": const("Nat"),
            "body": bvar(0),
        }
        syntax = decoder._decode_lean_syntax(lam, [])
        self.assertIsNotNone(syntax)
        self.assertEqual(syntax.name, "x")
        ir = ProofIR(theorem_name="numeric_binder", binders=[], assumptions=[], conclusion=Compare("eq", IntLit(0), IntLit(0)))
        emitter = _LeanEmitter(ir, self.registry)
        rendered = emitter._render_lean_expr_syntax(syntax)
        self.assertEqual(rendered, "(fun (x : _root_.Nat) => x)")
        self.assertNotIn("(11 :", rendered)

    def test_typed_map_local_scope_includes_nested_quantifiers_only(self) -> None:
        expression = {
            "k": "app",
            "fn": {"k": "const", "n": "DFunLike.coe"},
            "args": [
                const("LinearMap"), const("Fixture.Source"), const("Fixture.Target"),
                {"k": "bvar", "i": 2}, {"k": "bvar", "i": 1}, {"k": "bvar", "i": 0},
            ],
        }
        decoder = LeanExprDecoder()
        typed = decoder.decode_expr(expression, ["h", "map", "dictionary"])
        self.assertIsInstance(typed, TypedMapApplicationExpr)
        nested = DecodedStatement(
            theorem_name="Fixture.nested_map_scope",
            telescope_arguments=["map", "dictionary", "hz"],
            assumptions=[
                Assumption(
                    "hz",
                    Quantifier("forall", "h", SpaceType("Fixture.Source", "Type"), Compare("eq", typed, Var("h"))),
                )
            ],
            conclusion=Compare("eq", Var("map"), Var("map")),
        )
        kernel_certificate._validate_typed_map_refinement_boundary(nested)
        ir = ProofIR(
            theorem_name="nested_map_scope",
            binders=[],
            assumptions=[],
            conclusion=Compare("eq", Var("map"), Var("map")),
            telescope_order=["map", "dictionary"],
        )
        emitter = _LeanEmitter(ir, self.registry)
        emitted_prop = emitter._render_prop(
            nested.assumptions[0].prop,
            {"map": SpaceType("Map", "Type"), "dictionary": SpaceType("Dictionary", "Type")},
        )
        self.assertIn("∀ (h : Fixture.Source)", emitted_prop)
        self.assertIn("DFunLike.coe", emitted_prop)
        self.assertIn("h", emitted_prop)

        escaped = DecodedStatement(
            theorem_name="Fixture.escaped_map_scope",
            telescope_arguments=["map", "dictionary"],
            conclusion=Compare("eq", typed, Var("h")),
        )
        with self.assertRaisesRegex(ValueError, "outside its decoded scope: h"):
            kernel_certificate._validate_typed_map_refinement_boundary(escaped)

        future_expression = decoder.decode_expr(expression, ["future", "map", "dictionary"])
        future_reference = DecodedStatement(
            theorem_name="Fixture.future_map_scope",
            telescope_arguments=["map", "dictionary", "hz", "future"],
            binders=[Binder("future", SpaceType("Fixture.Source", "Type"))],
            assumptions=[Assumption("hz", Compare("eq", future_expression, Var("future")))],
            conclusion=Compare("eq", Var("map"), Var("map")),
        )
        with self.assertRaisesRegex(ValueError, "outside its decoded scope: future"):
            kernel_certificate._validate_typed_map_refinement_boundary(future_reference)

    def test_typed_map_application_retains_funlike_dictionary_and_local_identity(self) -> None:
        node = {
            "k": "app",
            "fn": {"k": "const", "n": "DFunLike.coe", "ls": [{"k": "zero"}]},
            "args": [
                {"k": "const", "n": "LinearMap"},
                {"k": "const", "n": "Fixture.Source"},
                {"k": "const", "n": "Fixture.Target"},
                {"k": "bvar", "i": 2},
                {"k": "bvar", "i": 1},
                {"k": "bvar", "i": 0},
            ],
        }
        decoder = LeanExprDecoder()
        decoded = decoder.decode_expr(node, ["input", "map", "coercion"])
        self.assertIsInstance(decoded, TypedMapApplicationExpr)
        self.assertEqual(decoded.map_kind, "LinearMap")
        self.assertEqual(decoded.local_dependencies, ("coercion", "map", "input"))
        self.assertEqual(decoded.function.children[0].name, "DFunLike.coe")
        self.assertEqual(decoded.function.children[4].local_id, "coercion")
        self.assertEqual(decoder.semantic_hazards, ["TYPED_MAP_APPLICATION_OUTSIDE_CERT_FRAGMENT"])

        ir = ProofIR(theorem_name="typed_map_application", binders=[], assumptions=[], conclusion=Compare("eq", IntLit(0), IntLit(0)))
        emitter = _LeanEmitter(ir, self.registry)
        emitter._local_id_names.update(decoded.local_dependencies)
        rendered = emitter._render_expr(decoded, {})
        self.assertIn("DFunLike.coe.{0}", rendered)
        self.assertIn("coercion", rendered)
        self.assertIn("map", rendered)
        self.assertIn("input", rendered)

        wrong_dictionary = {**node, "args": list(node["args"])}
        wrong_dictionary["args"][3] = {"k": "const", "n": "Fixture.wrongCoercion"}
        wrong = LeanExprDecoder().decode_expr(wrong_dictionary, ["input", "map", "coercion"])
        self.assertIsInstance(wrong, TypedMapApplicationExpr)
        self.assertEqual(wrong.function.children[4].name, "Fixture.wrongCoercion")
        self.assertNotEqual(wrong.function, decoded.function)

    def test_unknown_funlike_family_is_syntax_only_and_stays_hazardous(self) -> None:
        node = {
            "k": "app",
            "fn": {"k": "const", "n": "DFunLike.coe"},
            "args": [
                {"k": "const", "n": "ContinuousLinearMap"},
                {"k": "const", "n": "Fixture.Source"},
                {"k": "const", "n": "Fixture.Target"},
                {"k": "const", "n": "Fixture.inst"},
                {"k": "const", "n": "Fixture.map"},
                {"k": "const", "n": "Fixture.input"},
            ],
        }
        decoder = LeanExprDecoder()
        decoded = decoder.decode_expr(node, [])
        self.assertIsInstance(decoded, TypedMapApplicationExpr)
        self.assertEqual(decoded.map_kind, "DFunLike")
        self.assertEqual(decoder.semantic_hazards, ["TYPED_MAP_APPLICATION_OUTSIDE_CERT_FRAGMENT"])

    def test_module_basis_funlike_never_falls_through_as_certified_call(self) -> None:
        # This is the minimal form of a previous false certification: the
        # `Module.Basis` DFunLike family was not in the named-map whitelist,
        # so its coercion was decoded as an ordinary `basis x` call.
        basis_application = {
            "k": "app",
            "fn": const("DFunLike.coe", [{"k": "zero"}]),
            "args": [
                app("Module.Basis", const("Nat"), const("Nat")),
                const("Nat"),
                const("Nat"),
                const("Fixture.moduleBasisFunLike"),
                const("Fixture.basis"),
                bvar(0),
            ],
        }
        extracted = ExtractedDeclaration(
            name="Fixture.module_basis_application",
            kind="theorem",
            type_expr=forall(
                "x",
                const("Nat"),
                app("Eq", const("Nat"), basis_application, bvar(0)),
            ),
            type_pp="∀ x : Nat, basis x = x",
            has_value=False,
            value_expr=None,
            clean_axioms=True,
            profile=PROFILE_MATHLIB,
        )
        result = MorphReverseCompiler(
            REPO_ROOT,
            profile=PROFILE_MATHLIB,
            enable_compression=False,
            enable_discourse_drs=False,
            enable_prism_audit=False,
        ).decompile_extracted(extracted)
        self.assertIn("TYPED_MAP_APPLICATION_OUTSIDE_CERT_FRAGMENT", result.decoded.semantic_hazards)
        self.assertFalse(result.trust.statement_semantically_certified)
        self.assertFalse(result.trust.derivation_certified)
        self.assertFalse(result.decoded.cert_fragment_supported)
        self.assertIsInstance(result.decoded.conclusion, Compare)
        self.assertIsInstance(result.decoded.conclusion.left, TypedMapApplicationExpr)

    def test_generic_dependent_funlike_family_preserves_codomain_and_input(self) -> None:
        codomain = {
            "k": "lam",
            "n": "input",
            "bi": "default",
            "dom": const("Nat"),
            "body": app("Fin", app("Nat.succ", bvar(0))),
        }
        node = {
            "k": "app",
            "fn": const("DFunLike.coe", [{"k": "zero"}]),
            "args": [
                const("Fixture.DependentMap"),
                const("Nat"),
                codomain,
                bvar(2),
                bvar(1),
                bvar(0),
            ],
        }
        decoder = LeanExprDecoder()
        decoded = decoder.decode_expr(node, ["input", "map", "dictionary"])
        self.assertIsInstance(decoded, TypedMapApplicationExpr)
        self.assertEqual(decoded.map_kind, "DFunLike")
        self.assertEqual(decoded.local_dependencies, ("dictionary", "map", "input"))
        self.assertEqual(decoded.function.children[0].levels, ("0",))
        self.assertEqual(decoded.function.children[3].kind, "lam")
        self.assertNotEqual(decoded.function.children[3].name, "input")
        self.assertEqual(decoded.function.children[3].children[1].children[1].children[1].local_id,
                         decoded.function.children[3].name)
        self.assertEqual(decoded.argument.local_id, "input")
        self.assertEqual(
            decoder.semantic_hazards,
            ["TYPED_MAP_APPLICATION_OUTSIDE_CERT_FRAGMENT"],
        )
        kernel_certificate._validate_typed_map_application(
            decoded, ["input", "map", "dictionary"]
        )

        ir = ProofIR(
            theorem_name="dependent_funlike",
            binders=[],
            assumptions=[],
            conclusion=Compare("eq", IntLit(0), IntLit(0)),
        )
        emitter = _LeanEmitter(ir, self.registry)
        emitter._local_id_names.update(decoded.local_dependencies)
        rendered = emitter._render_expr(decoded, {})
        self.assertIn("Fixture.DependentMap", rendered)
        self.assertIn("Fin", rendered)
        self.assertIn("DFunLike.coe.{0}", rendered)
        self.assertIn("input", rendered)

        changed_codomain = {**node, "args": list(node["args"])}
        changed_codomain["args"][2] = {
            "k": "lam",
            "n": "input",
            "bi": "default",
            "dom": const("Nat"),
            "body": app("Fin", app("Nat.succ", app("Nat.succ", bvar(0)))),
        }
        changed = LeanExprDecoder().decode_expr(
            changed_codomain, ["input", "map", "dictionary"]
        )
        self.assertIsInstance(changed, TypedMapApplicationExpr)
        self.assertNotEqual(decoded.function, changed.function)

        escaped_input = {**node, "args": list(node["args"])}
        escaped_input["args"][5] = bvar(3)
        unsupported_decoder = LeanExprDecoder()
        unsupported = unsupported_decoder.decode_expr(
            escaped_input, ["input", "map", "dictionary"]
        )
        self.assertNotIsInstance(unsupported, TypedMapApplicationExpr)
        self.assertIn("UNINTERPRETED_LEAN_EXPR_OUTSIDE_SEMANTIC_MODEL", unsupported_decoder.semantic_hazards)

    def test_ring_hom_and_ring_equiv_applications_retain_exact_coercion(self) -> None:
        for map_kind in ("RingHom", "RingEquiv"):
            with self.subTest(map_kind=map_kind):
                node = {
                    "k": "app",
                    "fn": {"k": "const", "n": "DFunLike.coe", "ls": [{"k": "zero"}]},
                    "args": [
                        {"k": "const", "n": map_kind},
                        {"k": "const", "n": "Fixture.Source"},
                        {"k": "const", "n": "Fixture.Target"},
                        {"k": "bvar", "i": 2},
                        {"k": "bvar", "i": 1},
                        {"k": "bvar", "i": 0},
                    ],
                }
                decoder = LeanExprDecoder()
                decoded = decoder.decode_expr(node, ["input", "map", "dictionary"])
                self.assertIsInstance(decoded, TypedMapApplicationExpr)
                self.assertEqual(decoded.map_kind, map_kind)
                self.assertEqual(decoded.local_dependencies, ("dictionary", "map", "input"))
                self.assertEqual(decoded.function.children[0].name, "DFunLike.coe")
                self.assertEqual(decoded.function.children[4].local_id, "dictionary")
                self.assertEqual(decoder.semantic_hazards, ["TYPED_MAP_APPLICATION_OUTSIDE_CERT_FRAGMENT"])

                ir = ProofIR(theorem_name="typed_hom_application", binders=[], assumptions=[], conclusion=Compare("eq", IntLit(0), IntLit(0)))
                emitter = _LeanEmitter(ir, self.registry)
                emitter._local_id_names.update(decoded.local_dependencies)
                emitted = emitter._render_expr(decoded, {})
                self.assertIn("DFunLike.coe.{0}", emitted)
                self.assertIn("dictionary", emitted)
                self.assertIn("map", emitted)
                self.assertIn("input", emitted)

                changed = {**node, "args": list(node["args"])}
                changed["args"][3] = {"k": "const", "n": "Fixture.otherDictionary"}
                changed_expr = LeanExprDecoder().decode_expr(changed, ["input", "map", "dictionary"])
                self.assertIsInstance(changed_expr, TypedMapApplicationExpr)
                self.assertNotEqual(changed_expr.function, decoded.function)
                from dataclasses import replace

                with self.assertRaisesRegex(ValueError, "family does not match"):
                    kernel_certificate._validate_typed_map_application(
                        replace(decoded, map_kind="MonoidHom"),
                        ["input", "map", "dictionary"],
                    )
                with self.assertRaisesRegex(ValueError, "outside its decoded scope"):
                    kernel_certificate._validate_typed_map_application(decoded, [])

                changed_universe = {**node, "fn": {**node["fn"], "ls": [{"k": "param", "n": "u"}]}}
                changed_universe_expr = LeanExprDecoder().decode_expr(
                    changed_universe, ["input", "map", "dictionary"]
                )
                self.assertNotEqual(changed_universe_expr.function, decoded.function)
                changed_emitter = _LeanEmitter(ir, self.registry)
                changed_emitter._local_id_names.update(changed_universe_expr.local_dependencies)
                self.assertIn("DFunLike.coe.{u}", changed_emitter._render_expr(changed_universe_expr, {}))

    def test_equiv_to_fun_application_retains_complete_function(self) -> None:
        node = {
            "k": "app",
            "fn": {"k": "const", "n": "Equiv.toFun", "ls": [{"k": "zero"}, {"k": "zero"}]},
            "args": [
                {"k": "const", "n": "Nat"},
                {"k": "const", "n": "Nat"},
                {"k": "const", "n": "Fixture.e"},
                {"k": "const", "n": "Fixture.x"},
            ],
        }
        decoder = LeanExprDecoder()
        decoded = decoder.decode_expr(node, [])
        self.assertIsInstance(decoded, TypedMapApplicationExpr)
        self.assertEqual(decoded.map_kind, "Equiv")
        self.assertEqual(decoded.function.children[0].name, "Equiv.toFun")
        self.assertEqual(decoded.function.children[-1].name, "Fixture.e")
        self.assertEqual(decoder.semantic_hazards, ["TYPED_MAP_APPLICATION_OUTSIDE_CERT_FRAGMENT"])

    def test_ringhom_binder_type_preserves_scoped_dictionaries(self) -> None:
        expr = forall(
            "R",
            {"k": "sort", "level": {"k": "succ", "of": {"k": "zero"}}},
            forall(
                "S",
                {"k": "sort", "level": {"k": "succ", "of": {"k": "zero"}}},
                forall(
                    "ringInst",
                    app("Semiring", bvar(0)),
                    forall(
                        "targetInst",
                        app("Semiring", bvar(1)),
                        forall(
                            "f",
                            app("RingHom", bvar(3), bvar(2), bvar(1), bvar(0)),
                            const("True"),
                        ),
                        "instImplicit",
                    ),
                    "instImplicit",
                ),
            ),
        )
        decoded = decode_lean_declaration(
            ExtractedDeclaration(
                name="Fixture.ringhom_binder",
                kind="theorem",
                type_expr=expr,
                type_pp="∀ {R S} [ringInst : Semiring R] [targetInst : Semiring S], (f : RingHom R S), True",
                has_value=False,
                value_expr=None,
            )
        )
        f_binder = next(b for b in decoded.binders if b.name == "f")
        self.assertIn("@_root_.RingHom", f_binder.ty.render_lean())
        self.assertIn("_inst_1", f_binder.ty.render_lean())
        self.assertIn("_inst_2", f_binder.ty.render_lean())
        self.assertNotEqual(decoded.telescope_arguments[2], decoded.telescope_arguments[3])
        self.assertNotIn("SpaceType", f_binder.ty.render_ir())

    def test_typed_map_semantics_do_not_imply_certification(self) -> None:
        application = {
            "k": "app",
            "fn": {"k": "const", "n": "DFunLike.coe", "ls": [{"k": "zero"}]},
            "args": [
                {"k": "const", "n": "RingHom"},
                {"k": "const", "n": "Nat"},
                {"k": "const", "n": "Nat"},
                {"k": "const", "n": "Fixture.ringHomFunLike"},
                {"k": "const", "n": "Fixture.f"},
                {"k": "bvar", "i": 0},
            ],
        }
        extracted = ExtractedDeclaration(
            name="Fixture.map_application",
            kind="theorem",
            type_expr=forall(
                "x",
                const("Nat"),
                app("Eq", const("Nat"), application, bvar(0)),
            ),
            type_pp="∀ x : Nat, Fixture.f x = x",
            has_value=False,
            value_expr=None,
            clean_axioms=True,
        )
        result = MorphReverseCompiler(
            REPO_ROOT,
            profile=PROFILE_MATHLIB,
            enable_compression=False,
            enable_discourse_drs=False,
            enable_prism_audit=False,
        ).decompile_extracted(extracted)
        self.assertIn("TYPED_MAP_APPLICATION_OUTSIDE_CERT_FRAGMENT", result.decoded.semantic_hazards)
        self.assertFalse(result.trust.statement_semantically_certified)
        self.assertFalse(result.trust.derivation_certified)
        self.assertFalse(result.decoded.cert_fragment_supported)
        validated, _ir = kernel_certificate._decode_supported_ir(extracted, "map_application")
        self.assertIn("TYPED_MAP_APPLICATION_OUTSIDE_CERT_FRAGMENT", validated.semantic_hazards)

    def test_ideal_span_semantics_do_not_imply_certification(self) -> None:
        ideal_type = app("Ideal", const("Nat"))
        span = app(
            "Ideal.span",
            const("Nat"),
            const("Fixture.semiringInst"),
            const("Fixture.generators"),
        )
        extracted = ExtractedDeclaration(
            name="Fixture.ideal_span",
            kind="theorem",
            type_expr=app("Eq", ideal_type, span, const("Fixture.ideal")),
            type_pp="Ideal.span Fixture.generators = Fixture.ideal",
            has_value=False,
            value_expr=None,
            clean_axioms=True,
        )
        result = MorphReverseCompiler(
            REPO_ROOT,
            profile=PROFILE_MATHLIB,
            enable_compression=False,
            enable_discourse_drs=False,
            enable_prism_audit=False,
        ).decompile_extracted(extracted)
        self.assertIn("IDEAL_SPAN_OUTSIDE_CERT_FRAGMENT", result.decoded.semantic_hazards)
        self.assertFalse(result.trust.statement_semantically_certified)

    def test_ideal_span_preserves_semiring_and_generator_evidence(self) -> None:
        node = {
            "k": "app",
            "fn": {"k": "const", "n": "Ideal.span"},
            "args": [
                {"k": "bvar", "i": 2},
                {"k": "bvar", "i": 1},
                {"k": "bvar", "i": 0},
            ],
        }
        decoder = LeanExprDecoder()
        decoded = decoder.decode_expr(node, ["generators", "semiringInst", "ring"])
        self.assertIsInstance(decoded, IdealSpanExpr)
        self.assertEqual(decoded.local_dependencies, ("ring", "semiringInst", "generators"))
        self.assertEqual(decoder.semantic_hazards, ["IDEAL_SPAN_OUTSIDE_CERT_FRAGMENT"])

        ir = ProofIR(theorem_name="ideal_span", binders=[], assumptions=[], conclusion=Compare("eq", IntLit(0), IntLit(0)))
        emitter = _LeanEmitter(ir, self.registry)
        emitter._local_id_names.update(decoded.local_dependencies)
        rendered = emitter._render_expr(decoded, {})
        self.assertEqual(rendered, "(@_root_.Ideal.span ring semiringInst generators)")

        malformed = {**node, "args": node["args"][:-1]}
        self.assertNotIsInstance(LeanExprDecoder().decode_expr(malformed, []), IdealSpanExpr)

    def test_module_flat_instance_keeps_full_dependent_dictionary_telescope(self) -> None:
        flat_type = forall(
            "R",
            {"k": "sort", "level": {"k": "succ", "of": {"k": "zero"}}},
            forall(
                "M",
                {"k": "sort", "level": {"k": "succ", "of": {"k": "zero"}}},
                forall(
                    "ringInst", app("CommSemiring", bvar(1)),
                    forall(
                        "addInst", app("AddCommMonoid", bvar(1)),
                        forall(
                            "moduleInst", app("Module", bvar(3), bvar(2), bvar(1), bvar(0)),
                            forall(
                                "flatInst",
                                app("Module.Flat", bvar(4), bvar(3), bvar(2), bvar(1), bvar(0)),
                                const("True"),
                                "instImplicit",
                            ),
                            "instImplicit",
                        ),
                        "instImplicit",
                    ),
                    "instImplicit",
                ),
                "implicit",
            ),
            "implicit",
        )
        extracted = ExtractedDeclaration(
            name="Fixture.flat_context",
            kind="theorem",
            type_expr=flat_type,
            type_pp="",
            has_value=False,
            value_expr=None,
            profile=PROFILE_MATHLIB,
        )
        decoded = decode_lean_declaration(extracted)
        flat = next(tc for tc in decoded.typeclass_constraints if tc.class_name == "Module.Flat")
        self.assertIn("Module.Flat", flat.exact_type)
        self.assertEqual(
            flat.local_dependencies,
            ("R", "M", "_inst_1", "_inst_2", "_inst_3"),
        )
        self.assertEqual(decoded.telescope_arguments, ["R", "M", "_inst_1", "_inst_2", "_inst_3", "_inst_4"])
        ir = ProofIR(
            theorem_name="flat_context",
            binders=[
                TypedBinder("R", UniverseType("Type"), binder_info="implicit"),
                TypedBinder("M", UniverseType("Type"), binder_info="implicit"),
            ],
            assumptions=[],
            conclusion=decoded.conclusion,
            typeclass_constraints=list(decoded.typeclass_constraints),
            telescope_order=list(decoded.telescope_arguments),
        )
        emitted = emit_lean(ir, self.registry)
        signature = next(line for line in emitted.code.splitlines() if line.startswith("theorem flat_context"))
        self.assertIn("_inst_4", signature)
        self.assertIn("Module.Flat", signature)
        self.assertIn("_inst_1 _inst_2 _inst_3", signature)

    def test_debruijn_slots_match_newest_first_scoped_telescope(self) -> None:
        decoded = decode_lean_declaration(generic_application_fixture())
        expression = decoded.conclusion.left
        self.assertIsInstance(expression, LeanExprSyntax)
        # Lean's outer telescope is serialized oldest-first, while bvar slots
        # are newest-first. The bridge lemma localIndex_extend_fresh states
        # that adding a fresh binder occupies slot zero and shifts old slots.
        call_args = expression.node.children[1:]
        self.assertEqual([arg.local_id for arg in call_args], ["α", "_inst_1", "x"])
        newest_first = list(reversed(decoded.telescope_arguments))
        self.assertEqual(newest_first, ["x", "_inst_1", "α"])
        self.assertEqual(
            {identity: index for index, identity in enumerate(newest_first)},
            {"x": 0, "_inst_1": 1, "α": 2},
        )

    def test_unknown_dictionary_identity_fails_closed(self) -> None:
        ir = ProofIR(
            theorem_name="forged_local_dictionary",
            binders=[TypedBinder("x", SpaceType("Nat", "Nat"))],
            assumptions=[],
            conclusion=Compare(
                "eq",
                LeanExprSyntax(
                    node=LeanExprSyntaxNode("local", local_id="forged_dictionary"),
                    local_dependencies=("forged_dictionary",),
                ),
                IntLit(0),
            ),
            telescope_order=["x"],
        )
        with self.assertRaisesRegex(ValueError, "unknown local identities"):
            emit_lean(ir, self.registry)


if __name__ == "__main__":
    unittest.main()
