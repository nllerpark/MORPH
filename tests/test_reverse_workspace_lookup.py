"""Regression tests for external Lean workspace discovery and namespace-aware
theorem lookup.

Covers the uncommitted reverse-extractor fixes:
  - `discover_mathlib_workspace` must honor `MORPH_WORKSPACES` (os.pathsep-separated
    external workspaces) and fall back to any immediate sibling directory of the
    repo root carrying a prebuilt Mathlib package.
  - `resolve_theorem_names` must resolve unqualified names to their unique fully
    qualified declaration, pass qualified names through unchanged, and reject
    ambiguous base names with `AmbiguousDeclarationError` instead of guessing.
"""

from __future__ import annotations

import os
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from src.morph.env_config import discover_mathlib_workspace
from src.morph.reverse.lean_environment import (
    AmbiguousDeclarationError,
    resolve_theorem_names,
)


def _fake_prebuilt_mathlib(workspace: Path) -> None:
    olean = workspace / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean" / "Mathlib.olean"
    olean.parent.mkdir(parents=True, exist_ok=True)
    olean.write_bytes(b"")


def _fake_direct_mathlib(workspace: Path) -> None:
    (workspace / "Mathlib").mkdir(parents=True)
    olean = workspace / ".lake" / "build" / "lib" / "lean" / "Mathlib.olean"
    olean.parent.mkdir(parents=True, exist_ok=True)
    olean.write_bytes(b"")


class TestExternalWorkspaceDiscovery(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.base = Path(self._tmp.name).resolve()
        # Neutralize ambient env so discovery only sees the scenario we build.
        patcher = mock.patch.dict(
            os.environ,
            {"MORPH_MATHLIB_DIR": "", "MORPH_WORKSPACES": ""},
            clear=True,
        )
        patcher.start()
        self.addCleanup(patcher.stop)

    def test_morph_workspaces_env_var_is_discovered(self) -> None:
        repo = self.base / "repo"
        repo.mkdir()
        external = self.base / "external_ws"
        external.mkdir()
        _fake_prebuilt_mathlib(external)

        with mock.patch.dict(os.environ, {"MORPH_WORKSPACES": str(external)}):
            found = discover_mathlib_workspace(repo)

        self.assertIsNotNone(found)
        ws, pkg = found
        self.assertEqual(ws.resolve(), external)
        self.assertTrue(pkg.is_dir())

    def test_sibling_external_workspace_fallback(self) -> None:
        repo = self.base / "repo"
        repo.mkdir()
        sibling = self.base / "some-formalization"
        sibling.mkdir()
        _fake_prebuilt_mathlib(sibling)

        found = discover_mathlib_workspace(repo)

        self.assertIsNotNone(found)
        ws, _pkg = found
        self.assertEqual(ws.resolve(), sibling)

    def test_no_workspace_returns_none(self) -> None:
        repo = self.base / "repo"
        repo.mkdir()
        self.assertIsNone(discover_mathlib_workspace(repo))

    def test_standalone_mathlib_checkout_is_discovered_without_package_symlink(self) -> None:
        repo = self.base / "repo"
        repo.mkdir()
        isolated = self.base / "isolated-mathlib"
        isolated.mkdir()
        _fake_direct_mathlib(isolated)
        with mock.patch.dict(os.environ, {"MORPH_MATHLIB_DIR": str(isolated)}):
            found = discover_mathlib_workspace(repo)
        self.assertIsNotNone(found)
        ws, pkg = found
        self.assertEqual(ws, isolated)
        self.assertEqual(pkg, isolated)


class TestNamespaceAwareTheoremLookup(unittest.TestCase):
    def test_exact_and_qualified_names_pass_through(self) -> None:
        available = ["My.Lemmas.foo", "My.Other.bar"]
        self.assertEqual(
            resolve_theorem_names(["My.Lemmas.foo", "Missing.name"], available),
            ["My.Lemmas.foo", "Missing.name"],
        )

    def test_unqualified_name_resolves_to_unique_declaration(self) -> None:
        available = ["My.Lemmas.foo", "My.Other.bar"]
        self.assertEqual(resolve_theorem_names(["foo"], available), ["My.Lemmas.foo"])

    def test_ambiguous_unqualified_name_raises(self) -> None:
        available = ["My.Lemmas.foo", "My.Other.foo"]
        with self.assertRaises(AmbiguousDeclarationError) as ctx:
            resolve_theorem_names(["foo"], available)
        message = str(ctx.exception)
        self.assertIn("foo", message)
        self.assertIn("My.Lemmas.foo", message)
        self.assertIn("My.Other.foo", message)


if __name__ == "__main__":
    unittest.main()
