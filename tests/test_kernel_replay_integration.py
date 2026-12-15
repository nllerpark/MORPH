"""Generic pinned-Lean proof replay coverage (replay is not synthesis)."""

from __future__ import annotations

import subprocess
import tempfile
import unittest
from pathlib import Path

from src.morph.env_config import PROFILE_MATHLIB, discover_mathlib_workspace
from src.morph.reverse.lean_environment import extract_declarations
from src.morph.reverse.reverse_pipeline import MorphReverseCompiler


REPO_ROOT = Path(__file__).resolve().parents[1]
_FOUND = discover_mathlib_workspace(REPO_ROOT)


@unittest.skipUnless(_FOUND, "isolated pinned Mathlib workspace unavailable")
class TestGenericKernelReplayIntegration(unittest.TestCase):
    def test_source_statement_and_reconstructed_proof_are_kernel_checked(self) -> None:
        assert _FOUND is not None
        workspace, _mathlib = _FOUND
        source_root = workspace / "src"
        source_root.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="MorphReplayTest", dir=source_root) as temp_name:
            module_dir = Path(temp_name)
            module_name = module_dir.name
            source_file = module_dir / "ReplayFixture.lean"
            source = (
                "import Mathlib\n"
                f"namespace {module_name}\n"
                "theorem generic_replay (n : Nat) : n = n := rfl\n"
                f"end {module_name}\n"
            )
            source_file.write_text(source, encoding="utf-8")
            relative_module = source_file.relative_to(source_root).with_suffix("")
            module = ".".join((relative_module.parent / relative_module.name).parts)
            olean = workspace / ".lake" / "build" / "lib" / "lean" / relative_module.with_suffix(".olean")
            olean.parent.mkdir(parents=True, exist_ok=True)
            built = subprocess.run(
                ["lake", "env", "lean", str(source_file), "-o", str(olean)],
                cwd=workspace, capture_output=True, text=True, timeout=120, check=False,
            )
            self.assertEqual(built.returncode, 0, built.stdout + built.stderr)

            declaration_name = f"{module_name}.generic_replay"
            extracted = extract_declarations(
                [declaration_name], workspace, profile=PROFILE_MATHLIB,
                lean_source=source, source_file=str(source_file), value_depth=128,
                include_transitive_deps=True, proof_dag=True, timeout=120,
            )[0]
            self.assertTrue(extracted.ok, extracted.error)
            self.assertTrue(extracted.has_value)
            self.assertTrue(extracted.clean_axioms)

            result = MorphReverseCompiler(
                REPO_ROOT, profile=PROFILE_MATHLIB, enable_compression=False,
                enable_discourse_drs=False, enable_prism_audit=False,
            ).decompile_extracted(
                extracted, roundtrip=True, kernel_workspace=workspace,
                kernel_bundle=[extracted],
            )
            self.assertEqual(result.roundtrip_status, "KERNEL_RECONSTRUCTION_VERIFIED")
            self.assertTrue(result.trust.statement_semantically_certified)
            self.assertTrue(result.trust.derivation_certified)
            self.assertTrue(result.trust.round_trip_verified)
            receipts = [
                receipt for receipt in result.kernel_certificate_receipts
                if receipt["declaration"] == declaration_name
            ]
            self.assertEqual(len(receipts), 1)
            receipt = receipts[0]
            self.assertTrue(receipt["kernel_checked"])
            self.assertTrue(receipt["statement_definitional_equal"])
            self.assertTrue(receipt["source_emitted_statement_definitional_equal"])
            self.assertEqual(receipt["dependency_differences"], ())
            self.assertTrue(set(receipt["axioms"]) <= {"propext", "Quot.sound", "Classical.choice"})

    def test_tensor_and_nat_card_retain_hazards_until_kernel_replay_discharges(self) -> None:
        assert _FOUND is not None
        workspace, _mathlib = _FOUND
        source_root = workspace / "src"
        source_root.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="MorphTensorReplay", dir=source_root) as temp_name:
            module_dir = Path(temp_name)
            module_name = module_dir.name
            source_file = module_dir / "TensorCardFixture.lean"
            source = (
                "import Mathlib.LinearAlgebra.TensorProduct.Basic\n"
                "import Mathlib.SetTheory.Cardinal.Finite\n"
                "open scoped TensorProduct\n"
                f"namespace {module_name}\n"
                "theorem tensor_add_replay {R M N : Type} [CommSemiring R] [AddCommMonoid M] "
                "[AddCommMonoid N] [Module R M] [Module R N] (m₁ m₂ : M) (n : N) :\n"
                "    (m₁ + m₂) ⊗ₜ[R] n = m₁ ⊗ₜ[R] n + m₂ ⊗ₜ[R] n :=\n"
                "  TensorProduct.add_tmul m₁ m₂ n\n"
                "theorem nat_card_fintype_replay {α : Type} [Fintype α] : Nat.card α = Fintype.card α :=\n"
                "  Nat.card_eq_fintype_card\n"
                "theorem nat_card_fin_opaque (n : Nat) : Nat.card (Fin n) = n := Nat.card_fin n\n"
                f"end {module_name}\n"
            )
            source_file.write_text(source, encoding="utf-8")
            relative_module = source_file.relative_to(source_root).with_suffix("")
            olean = workspace / ".lake" / "build" / "lib" / "lean" / relative_module.with_suffix(".olean")
            olean.parent.mkdir(parents=True, exist_ok=True)
            built = subprocess.run(
                ["lake", "env", "lean", str(source_file), "-o", str(olean)],
                cwd=workspace, capture_output=True, text=True, timeout=180, check=False,
            )
            self.assertEqual(built.returncode, 0, built.stdout + built.stderr)

            decls = [
                f"{module_name}.tensor_add_replay",
                f"{module_name}.nat_card_fintype_replay",
                f"{module_name}.nat_card_fin_opaque",
            ]
            extracted_list = extract_declarations(
                decls, workspace, profile=PROFILE_MATHLIB,
                lean_source=source, source_file=str(source_file), value_depth=512,
                include_transitive_deps=True, proof_dag=True, timeout=180,
            )
            compiler = MorphReverseCompiler(
                REPO_ROOT, profile=PROFILE_MATHLIB, enable_compression=False,
                enable_discourse_drs=False, enable_prism_audit=False,
            )

            # 1. Without kernel replay: ALL three MUST block statement_semantically_certified
            for ex in extracted_list:
                self.assertTrue(ex.ok, ex.error)
                no_rt = compiler.decompile_extracted(ex, roundtrip=False)
                self.assertFalse(no_rt.trust.statement_semantically_certified, ex.name)
                self.assertFalse(no_rt.trust.round_trip_verified, ex.name)

            # 2. Decoded TensorProduct + Nat.card/Fintype.card discharge cleanly via kernel replay
            for ex in extracted_list[:2]:
                rt = compiler.decompile_extracted(
                    ex, roundtrip=True, kernel_workspace=workspace, kernel_bundle=[ex],
                )
                self.assertEqual(rt.roundtrip_status, "KERNEL_RECONSTRUCTION_VERIFIED", ex.name)
                self.assertTrue(rt.trust.round_trip_verified, ex.name)
                self.assertTrue(rt.trust.statement_semantically_certified, ex.name)
                receipts = [r for r in rt.kernel_certificate_receipts if r["declaration"] == ex.name]
                self.assertEqual(len(receipts), 1)
                self.assertTrue(receipts[0]["kernel_checked"])
                self.assertTrue(receipts[0]["statement_definitional_equal"])
                self.assertTrue(set(receipts[0]["axioms"]) <= {"propext", "Quot.sound", "Classical.choice"})

            # 3. Opaque statement argument (`Nat.card (Fin n)`) fails closed even with replay
            opaque_rt = compiler.decompile_extracted(
                extracted_list[2], roundtrip=True, kernel_workspace=workspace,
                kernel_bundle=[extracted_list[2]],
            )
            self.assertEqual(opaque_rt.roundtrip_status, "KERNEL_RECONSTRUCTION_FAILED")
            self.assertFalse(opaque_rt.trust.round_trip_verified)
            self.assertFalse(opaque_rt.trust.statement_semantically_certified)


if __name__ == "__main__":
    unittest.main()
