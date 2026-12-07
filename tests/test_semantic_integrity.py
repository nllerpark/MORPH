"""Regression tests for the Semantic Integrity Layer.

The tests exercise the fingerprint‑embedding workflow and verify that the
integrity check fails when the source is modified after translation.
"""

import unittest
from pathlib import Path

import src.semantic_integrity as si


class TestSemanticIntegrity(unittest.TestCase):
    def setUp(self):
        # Create a temporary source file.
        self.src = Path("tmp_src.py")
        self.dst = Path("tmp_out.lean")
        self.src.write_text("1 + 2")
        # Generate Lean file with fingerprint.
        si.generate_with_fingerprint(self.src, self.dst)

    def tearDown(self):
        # Clean up temporary files.
        for p in (self.src, self.dst):
            try:
                p.unlink()
            except FileNotFoundError:
                pass

    def test_fingerprint_matches(self):
        """The fingerprint should match the original source."""
        self.assertTrue(si.verify_fingerprint(self.src, self.dst))

    def test_fingerprint_mismatch(self):
        """Changing the source after generation must break the check."""
        # Modify source after the Lean file has been created.
        self.src.write_text("2 + 3")
        self.assertFalse(si.verify_fingerprint(self.src, self.dst))


if __name__ == "__main__":
    unittest.main()

