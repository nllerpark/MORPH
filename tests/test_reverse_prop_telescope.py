"""Production self-hosted round-trip regression for proposition telescopes."""
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from src.morph.pipeline import MorphCompiler
from src.morph.reverse.reverse_pipeline import MorphReverseCompiler
from src.morph.diagnostics import ProofStatus

ROOT = Path(__file__).resolve().parents[1]

class TestPropTelescope(unittest.TestCase):
    def test_weakening_roundtrip(self):
        source = "Theorem telescope_weakening:\nLet p, q in Prop.\nAssume hp: p.\nAssume hq: q.\nTherefore p.\nQED."
        statement = r"\forall p, q : Prop, p \implies (q \implies p)"
        c = MorphCompiler(ROOT, profile="lean-core")
        first = c.compile_and_verify(proof_source=source, proof_frontend="discourse", statement_source=statement, verify=True)
        self.assertEqual(first.status, ProofStatus.PROVED)
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "source.lean"
            path.write_text(first.lean_code)
            rev = MorphReverseCompiler(ROOT, profile="lean-core").decompile_lean_file(path, theorem_names=["telescope_weakening"], roundtrip=True)[0]
        self.assertEqual([b.name for b in rev.decoded.binders], ["p", "q"])
        self.assertEqual([a.name for a in rev.decoded.assumptions], ["hp", "hq"])
        self.assertFalse(rev.decoded.type_params)
        restored = rev.discourse.controlled_discourse
        second = c.compile_and_verify(proof_source=restored, proof_frontend="discourse", statement_source=statement, verify=True)
        self.assertEqual(second.status, ProofStatus.PROVED)
        self.assertTrue(second.axiom_audit.clean)
        self.assertTrue(second.statement_check.equivalence_certified)
        mutated = restored.replace("Assume hq: q.", "")
        self.assertNotEqual(mutated, restored)
        bad = c.compile_and_verify(proof_source=mutated, proof_frontend="discourse", statement_source=statement, verify=True)
        self.assertNotEqual(bad.status, ProofStatus.PROVED)
