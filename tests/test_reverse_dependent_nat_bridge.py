from __future__ import annotations

import subprocess
import tempfile
import unittest
import json
from pathlib import Path

from src.morph.ast_nodes import LeanExprSyntaxNode
from src.morph.reverse.dependent_nat_bridge import canonical_wire_json, decode_nat_expr


def _const(name: str, *, levels: tuple[str, ...] = ()) -> LeanExprSyntaxNode:
    return LeanExprSyntaxNode("const", name=name, levels=levels)


def _nat(value: int) -> LeanExprSyntaxNode:
    return LeanExprSyntaxNode("nat", value=value)


def _local(identity: str) -> LeanExprSyntaxNode:
    return LeanExprSyntaxNode("local", local_id=identity)


def _app(name: str, *args: LeanExprSyntaxNode, levels: tuple[str, ...] = ()) -> LeanExprSyntaxNode:
    return LeanExprSyntaxNode("app", children=(_const(name, levels=levels), *args))


def _curried(head: LeanExprSyntaxNode, *args: LeanExprSyntaxNode) -> LeanExprSyntaxNode:
    result = head
    for argument in args:
        result = LeanExprSyntaxNode("app", children=(result, argument))
    return result


def _fin_zero_at_succ(index: LeanExprSyntaxNode, *, proof_index: LeanExprSyntaxNode | None = None,
                      zero: LeanExprSyntaxNode | None = None) -> LeanExprSyntaxNode:
    bound = _app("Nat.succ", index)
    nat_zero = zero or _curried(
        _const("OfNat.ofNat", levels=("0",)), _const("Nat"), _nat(0),
        _curried(_const("instOfNatNat"), _nat(0)),
    )
    witness = _app("Nat.succ_pos", proof_index or index)
    return _curried(_const("Fin.mk"), bound, nat_zero, witness)


def _lambda(name: str, body: LeanExprSyntaxNode, *, domain: LeanExprSyntaxNode | None = None,
            binder_info: str = "default") -> LeanExprSyntaxNode:
    return LeanExprSyntaxNode(
        "lam", name=name, binder_info=binder_info,
        children=(domain or _const("Nat"), body),
    )


def _lean_wire_node(node: LeanExprSyntaxNode) -> str:
    children = ", ".join(_lean_wire_node(child) for child in node.children)
    return (
        f"⟨{json.dumps(node.kind)}, {json.dumps(node.name)}, {json.dumps(node.local_id)}, "
        f"{node.value}, {json.dumps(node.levels)}, [{children}], {json.dumps(node.binder_info)}⟩"
    )


class TestDependentNatSyntaxBridge(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        result = subprocess.run(
            ["lake", "build", "MorphNatWireRoundtrip"],
            cwd=Path(__file__).resolve().parents[1],
            text=True,
            capture_output=True,
            check=False,
        )
        if result.returncode:
            raise RuntimeError(result.stdout + result.stderr)

    def test_arithmetic_roundtrips_bind_actual_python_wire_in_lean(self) -> None:
        from src.morph.reverse.dependent_nat_bridge import (
            certify_serialized_wire_in_lean,
            extract_closed_syntax_node,
        )
        from src.morph.reverse.lean_environment import extract_declarations

        repo_root = Path(__file__).resolve().parents[1]
        source = "namespace NatWireProbe\ndef original : Nat := Nat.succ (2 + 3) + 4\nend NatWireProbe"
        actual, = extract_declarations(["NatWireProbe.original"], repo_root, lean_source=source)
        self.assertTrue(actual.ok, actual.error)
        self.assertIsNotNone(actual.value_expr)
        node = extract_closed_syntax_node(actual.value_expr)
        self.assertIsNotNone(node)
        original_wire = canonical_wire_json(node)
        receipt = certify_serialized_wire_in_lean(node, repo_root)
        self.assertTrue(receipt.accepted, receipt.to_dict())

        canonical = _app("Nat.add", _app("Nat.succ", _app("Nat.add", _nat(2), _nat(3))), _nat(4))
        canonical_wire = canonical_wire_json(canonical)
        self.assertNotEqual(original_wire, canonical_wire)
        rendered = decode_nat_expr(node, ()).render_lean((), {})
        checks = source + f"""
namespace NatWireProbe
open Morph.DependentCore Morph.DependentCore.Serialized Morph.DependentCore.Serialized.Wire
def originalWire : String := {json.dumps(original_wire)}
def canonicalWire : String := {json.dumps(canonical_wire)}
def expected : NatExpr 0 := .add (.successor (.add (.literal 2) (.literal 3))) (.literal 4)
def pythonEmitted : Nat := {rendered}
def receivedNode : Node := {_lean_wire_node(node)}
def canonicalNode : Node := {_lean_wire_node(canonical)}

theorem canonicalEncoding : canonicalNode = encodeNatNode emptyScope expected := rfl

theorem receivedSourceRoundtrip :
    NatSourceEquiv emptyScope 511 (natWireDepth expected) receivedNode canonicalNode :=
  sourceNat_roundtrip emptyScope 511 receivedNode expected rfl

theorem targetRoundtrip : compileNatNode 511 emptyScope canonicalNode = some expected :=
  compileNatNode_complete emptyScope 511 expected (by decide)

theorem emittedValuesAgree :
    original = evalNatExpr expected Fin.elim0 ∧ pythonEmitted = evalNatExpr expected Fin.elim0 :=
  ⟨rfl, rfl⟩

theorem semanticEquivalenceCanReorderSlots :
    let x : NatExpr 2 := .var 0
    let y : NatExpr 2 := .var 1
    NatTargetEquiv (.add x y) (.add y x) ∧ targetNatSlots (.add x y) ≠ targetNatSlots (.add y x) := by
  exact ⟨fun env => Nat.add_comm (env 0) (env 1), by decide⟩

def checkReceipt (wire : String) : Bool :=
  match certifyClosedWireWithBinding wire with
  | .ok ⟨original, _, _, ⟨.natural, .natural term⟩⟩ => original == wire && term == expected
  | _ => false
end NatWireProbe
"""
        names = ("canonicalEncoding", "receivedSourceRoundtrip", "targetRoundtrip",
                 "emittedValuesAgree", "semanticEquivalenceCanReorderSlots")
        checked = extract_declarations(
            [f"NatWireProbe.{name}" for name in names], repo_root,
            imports=["MorphNatWireRoundtrip"], lean_source=checks, timeout=120, value_depth=1,
        )
        self.assertEqual(len(checked), len(names))
        for item in checked:
            self.assertTrue(item.ok, item.error)
            self.assertTrue(item.clean_axioms, (item.name, item.axioms))

        wire_check = subprocess.run(
            ["lake", "env", "lean", "--stdin"], cwd=repo_root, text=True, capture_output=True,
            input="import MorphNatWireRoundtrip\n" + checks + (
                "#eval NatWireProbe.checkReceipt NatWireProbe.originalWire"
                " && NatWireProbe.checkReceipt NatWireProbe.canonicalWire\n"
            ),
            timeout=120, check=False,
        )
        self.assertEqual(wire_check.returncode, 0, wire_check.stdout + wire_check.stderr)
        self.assertEqual(wire_check.stdout.strip(), "true")

    def test_serialized_ir_resolves_stable_ids_and_compiles_emitted_lean(self) -> None:
        source_node = _app(
            "Nat.add",
            _app("Nat.succ", _local("binder-inner")),
            _nat(2),
        )
        serialized = source_node.to_dict()
        restored = LeanExprSyntaxNode.from_dict(serialized)
        checked = decode_nat_expr(restored, ["binder-outer", "binder-inner"])

        self.assertEqual(checked.evaluate([9, 5]), 12)
        emitted = checked.render_lean(
            ["binder-outer", "binder-inner"],
            {"binder-outer": "x", "binder-inner": "y"},
        )
        self.assertEqual(emitted, "Nat.add (Nat.succ (y)) (2)")

        with tempfile.TemporaryDirectory() as temp_dir:
            source = Path(temp_dir) / "dependent_nat_emitted.lean"
            source.write_text(f"def emittedNat (x y : Nat) : Nat := {emitted}\n")
            result = subprocess.run(
                ["lake", "env", "lean", str(source)],
                cwd=Path(__file__).resolve().parents[1],
                text=True,
                capture_output=True,
                check=False,
            )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_serialized_dependent_lambda_application_compiles(self) -> None:
        source_node = LeanExprSyntaxNode(
            "app",
            children=(
                _lambda("y", _app("Nat.add", _local("y"), _local("outer"))),
                _nat(3),
            ),
        )
        checked = decode_nat_expr(
            LeanExprSyntaxNode.from_dict(source_node.to_dict()), ["outer"]
        )
        self.assertEqual(checked.evaluate([4]), 7)
        emitted = checked.render_lean(["outer"], {"outer": "x"})
        self.assertEqual(emitted, "((fun (y : Nat) => Nat.add (y) (x))) (3)")

        with tempfile.TemporaryDirectory() as temp_dir:
            source = Path(temp_dir) / "dependent_nat_lambda.lean"
            source.write_text(f"def emittedNat (x : Nat) : Nat := {emitted}\n")
            result = subprocess.run(
                ["lake", "env", "lean", str(source)],
                cwd=Path(__file__).resolve().parents[1],
                text=True,
                capture_output=True,
                check=False,
            )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_checked_fin_valued_lambda_compiles_with_matching_evidence(self) -> None:
        node = _lambda("n", _fin_zero_at_succ(_local("n")))
        checked = decode_nat_expr(LeanExprSyntaxNode.from_dict(node.to_dict()), [])
        self.assertEqual(checked.evaluate([])(7), 0)
        emitted = checked.render_lean([], {"n": "n"})
        self.assertEqual(emitted, "(fun (n : Nat) => ⟨0, Nat.succ_pos (n)⟩)")

        with tempfile.TemporaryDirectory() as temp_dir:
            source = Path(temp_dir) / "dependent_fin_lambda.lean"
            source.write_text(
                f"def emittedFin : (n : Nat) → Fin (Nat.succ n) := {emitted}\n"
            )
            result = subprocess.run(
                ["lake", "env", "lean", str(source)],
                cwd=Path(__file__).resolve().parents[1],
                text=True,
                capture_output=True,
                check=False,
            )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_fin_bridge_rejects_mutated_scope_index_universe_and_evidence(self) -> None:
        good = _fin_zero_at_succ(_local("n"))
        bad_nodes = (
            _fin_zero_at_succ(_local("missing")),
            _fin_zero_at_succ(_local("n"), proof_index=_app("Nat.succ", _local("n"))),
            _fin_zero_at_succ(
                _local("n"),
                zero=_curried(
                    _const("OfNat.ofNat", levels=("u_1",)), _const("Nat"), _nat(0),
                    _curried(_const("instOfNatNat"), _nat(0)),
                ),
            ),
            _curried(_const("Fin.mk", levels=("u_1",)),
                     _app("Nat.succ", _local("n")),
                     _curried(_const("OfNat.ofNat", levels=("0",)), _const("Nat"), _nat(0),
                              _curried(_const("instOfNatNat"), _nat(0))),
                     _app("Nat.succ_pos", _local("n"))),
        )
        for bad in bad_nodes:
            with self.subTest(bad=bad):
                wrapped = _lambda("n", bad)
                with self.assertRaises(ValueError):
                    decode_nat_expr(LeanExprSyntaxNode.from_dict(wrapped.to_dict()), [])
        with self.assertRaisesRegex(ValueError, "only as a lambda result"):
            decode_nat_expr(LeanExprSyntaxNode.from_dict(good.to_dict()), ["n"])

    def test_fail_closed_scope_and_index_cases(self) -> None:
        with self.assertRaisesRegex(ValueError, "shadowed"):
            decode_nat_expr(_local("same"), ["same", "same"])
        with self.assertRaisesRegex(ValueError, "outside its checked scope"):
            decode_nat_expr(_local("missing"), ["outer"])
        with self.assertRaisesRegex(ValueError, "outside the environment"):
            decode_nat_expr(_local("outer"), ["outer"]).evaluate([])

    def test_fail_closed_mutated_operation_universe_dictionary_and_codomain(self) -> None:
        for bad in (
            _app("Nat.add", _nat(1)),
            _app("Nat.succ", _nat(1), _nat(2)),
            _app("Nat.add", _nat(1), _nat(2), _nat(3)),
            _app("Nat.add", _nat(1), _nat(2), _const("instAddNat")),
            _app("Nat.add", _nat(1), _nat(2), levels=("u_1",)),
            _app("Fin", _nat(3)),
        ):
            with self.subTest(bad=bad):
                with self.assertRaises(ValueError):
                    decode_nat_expr(LeanExprSyntaxNode.from_dict(bad.to_dict()), [])

    def test_fail_closed_lambda_scope_domain_and_binder_mutations(self) -> None:
        cases = (
            (_lambda("outer", _local("outer")), ["outer"], "shadows"),
            (_lambda("y", _local("absent")), [], "outside its checked scope"),
            (_lambda("y", _local("y"), domain=_app("Fin", _nat(2))), [], "Nat lambda domains"),
            (_lambda("y", _local("y"), binder_info="instImplicit"), [], "binder shape"),
            (_lambda("y", _app("Fin", _nat(2))), [], "unsupported Nat constant"),
        )
        for node, scope, error in cases:
            with self.subTest(node=node):
                with self.assertRaisesRegex(ValueError, error):
                    decode_nat_expr(LeanExprSyntaxNode.from_dict(node.to_dict()), scope)

    def test_actual_python_wire_is_independently_checked_and_bound_in_lean(self) -> None:
        good_node = _lambda("n", _fin_zero_at_succ(_local("n")))
        good_wire = canonical_wire_json(good_node)
        bad_scope_wire = canonical_wire_json(
            _lambda("n", _fin_zero_at_succ(_local("other")))
        )
        bad_positive_wire = canonical_wire_json(
            _lambda("n", _fin_zero_at_succ(
                _local("n"), proof_index=_app("Nat.succ", _local("n"))
            ))
        )
        bad_universe_wire = canonical_wire_json(
            _lambda("n", _fin_zero_at_succ(
                _local("n"),
                zero=_curried(
                    _const("OfNat.ofNat", levels=("u_1",)), _const("Nat"), _nat(0),
                    _curried(_const("instOfNatNat"), _nat(0)),
                ),
            ))
        )
        duplicate_key_wire = good_wire.replace('"kind":"lam"', '"kind":"lam","kind":"lam"', 1)
        unknown_field_wire = good_wire.replace('"kind":"lam"', '"extra":0,"kind":"lam"', 1)
        forged_index_wire = good_wire.replace('"kind":"lam"', '"index":0,"kind":"lam"', 1)
        noncanonical_whitespace_wire = good_wire.replace('{"binder_info"', '{ "binder_info"', 1)

        wires = [good_wire, bad_scope_wire, bad_positive_wire, bad_universe_wire,
                 duplicate_key_wire, unknown_field_wire, forged_index_wire,
                 noncanonical_whitespace_wire]
        results = ["true", "false", "false", "false", "false", "false", "false", "false"]
        evaluations = "\n".join(
            f"#eval (certifyClosedWireWithBinding {json.dumps(wire)}).isOk"
            for wire in wires
        )
        with tempfile.TemporaryDirectory() as temp_dir:
            source = Path(temp_dir) / "actual_python_wire.lean"
            source.write_text(
                "import MorphSerializedWire\nopen Morph.DependentCore.Serialized.Wire\n"
                + evaluations + "\n"
            )
            result = subprocess.run(
                ["lake", "env", "lean", str(source)],
                cwd=Path(__file__).resolve().parents[1],
                text=True,
                capture_output=True,
                check=False,
            )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        observed = [line.strip() for line in (result.stdout + result.stderr).splitlines()
                    if line.strip() in ("true", "false")]
        self.assertEqual(observed, results, result.stdout + result.stderr)

    def test_production_reverse_pipeline_certifies_closed_dependent_nat_fin_wire(self) -> None:
        from src.morph.reverse.dependent_nat_bridge import (
            WIRE_THEOREM_BASIS,
            certify_raw_wire_json_in_lean,
        )
        from src.morph.reverse.reverse_pipeline import MorphReverseCompiler

        repo_root = Path(__file__).resolve().parents[1]
        lean_src = (
            "def prodFinZeroDep : (n : Nat) → Fin (Nat.succ n) :=\n"
            "  fun n => Fin.mk (0 : Nat) (Nat.succ_pos n)\n"
        )
        with tempfile.TemporaryDirectory() as temp_dir:
            lean_file = Path(temp_dir) / "prod_wire.lean"
            lean_file.write_text(lean_src, encoding="utf-8")
            compiler = MorphReverseCompiler(repo_root=repo_root, profile="lean-core")
            results = compiler.decompile_lean_file(lean_file, theorem_names=["prodFinZeroDep"])
            self.assertEqual(len(results), 1)
            cert = results[0].serialized_wire_certificate
            self.assertIsNotNone(cert)
            self.assertTrue(cert["applicable"], cert)
            self.assertTrue(cert["accepted"], cert)
            self.assertEqual(cert["theorem_basis"], WIRE_THEOREM_BASIS)
            self.assertEqual(results[0].sync_manifest.get("serialized_wire_certificate"), cert)

            # Isolated ablation toggle must disable wire certification cleanly
            ablated = MorphReverseCompiler(
                repo_root=repo_root, profile="lean-core", enable_serialized_wire_cert=False
            )
            ab_results = ablated.decompile_lean_file(lean_file, theorem_names=["prodFinZeroDep"])
            self.assertIsNone(ab_results[0].serialized_wire_certificate)

        # Negative control: forged wire JSON fails closed in production helper
        forged_wire = '{"kind":"lam","extra":1,"name":"n","binder_info":"default","children":[]}'
        forged_receipt = certify_raw_wire_json_in_lean(forged_wire, repo_root)
        self.assertTrue(forged_receipt.applicable)
        self.assertFalse(forged_receipt.accepted)

    def test_elaborated_ofnat_nonzero_and_hadd_wire_positive_and_adversarial(self) -> None:
        from src.morph.reverse.dependent_nat_bridge import (
            WIRE_THEOREM_BASIS,
            certify_raw_wire_json_in_lean,
        )
        from src.morph.reverse.reverse_pipeline import MorphReverseCompiler

        repo_root = Path(__file__).resolve().parents[1]
        lean_src = (
            "def prodOfNatAdd : Nat → Nat := fun k => Nat.add (Nat.succ k) 7\n"
            "def prodHAddLam : Nat → Nat := fun k => (k + 1) + 7\n"
            "def prodBetaApp : Nat := (fun m : Nat => Nat.add m (Nat.succ 2)) 5\n"
        )
        with tempfile.TemporaryDirectory() as temp_dir:
            lean_file = Path(temp_dir) / "prod_ofnat_hadd.lean"
            lean_file.write_text(lean_src, encoding="utf-8")
            compiler = MorphReverseCompiler(repo_root=repo_root, profile="lean-core")
            results = compiler.decompile_lean_file(
                lean_file, theorem_names=["prodOfNatAdd", "prodHAddLam", "prodBetaApp"]
            )
            self.assertEqual(len(results), 3)
            for res in results:
                cert = res.serialized_wire_certificate
                self.assertIsNotNone(cert, res.extracted.name)
                self.assertTrue(cert["applicable"], (res.extracted.name, cert))
                self.assertTrue(cert["accepted"], (res.extracted.name, cert))
                self.assertEqual(cert["theorem_basis"], WIRE_THEOREM_BASIS)

        # Adversarial negative control 1: mismatched OfNat literal vs instOfNatNat value (7 vs 3)
        bad_ofnat = _curried(
            _const("OfNat.ofNat", levels=("0",)), _const("Nat"), _nat(7),
            _curried(_const("instOfNatNat"), _nat(3)),
        )
        with self.assertRaises(ValueError):
            decode_nat_expr(bad_ofnat, [])
        self.assertFalse(certify_raw_wire_json_in_lean(canonical_wire_json(bad_ofnat), repo_root).accepted)

        # Adversarial negative control 2: wrong HAdd universe level or wrong Add instance
        bad_hadd_levels = _curried(
            _const("HAdd.hAdd", levels=("0", "u_1", "0")),
            _const("Nat"), _const("Nat"), _const("Nat"),
            _curried(_const("instHAdd", levels=("0",)), _const("Nat"), _const("instAddNat")),
            _nat(1), _nat(2),
        )
        with self.assertRaises(ValueError):
            decode_nat_expr(bad_hadd_levels, [])
        self.assertFalse(certify_raw_wire_json_in_lean(canonical_wire_json(bad_hadd_levels), repo_root).accepted)

        bad_hadd_inst = _curried(
            _const("HAdd.hAdd", levels=("0", "0", "0")),
            _const("Nat"), _const("Nat"), _const("Nat"),
            _curried(_const("instHAdd", levels=("0",)), _const("Nat"), _const("instAddInt")),
            _nat(1), _nat(2),
        )
        with self.assertRaises(ValueError):
            decode_nat_expr(bad_hadd_inst, [])
        self.assertFalse(certify_raw_wire_json_in_lean(canonical_wire_json(bad_hadd_inst), repo_root).accepted)


if __name__ == "__main__":
    unittest.main()
