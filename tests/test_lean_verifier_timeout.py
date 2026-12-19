"""A timed-out Lean process cannot certify even if it printed an axiom report."""

from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch

from src.morph.backend.verifier import verify_lean_code
from src.morph.diagnostics import SourceMap


class TestLeanVerifierTimeout(unittest.TestCase):
    def test_timeout_preserves_partial_output_and_fails_closed(self):
        output = b"'MorphGenerated.fixture' does not depend on any axioms\n"
        error = b"Lean was still checking later commands\n"
        timeout = subprocess.TimeoutExpired(["lake", "env", "lean"], 120, output=output, stderr=error)
        with patch("src.morph.backend.verifier.subprocess.run", side_effect=timeout):
            result = verify_lean_code(
                "theorem fixture : True := True.intro", "fixture", SourceMap(),
                Path.cwd(), timeout_seconds=120,
            )
        self.assertFalse(result.succeeded)
        self.assertIsNone(result.axiom_audit)
        self.assertEqual(result.stdout, output.decode())
        self.assertEqual(result.stderr, error.decode())
        self.assertEqual([diagnostic.code for diagnostic in result.diagnostics], ["VERIFICATION_TIMEOUT"])
