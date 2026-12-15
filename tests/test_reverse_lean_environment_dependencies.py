from __future__ import annotations

import unittest
from pathlib import Path

from src.morph.env_config import PROFILE_CORE
from src.morph.reverse.lean_environment import extract_declarations


REPO_ROOT = Path(__file__).resolve().parents[1]
SOURCE = """import Lean
namespace MorphDependencyCacheFixture
theorem base : True := True.intro
theorem left : True := base
theorem right : True := base
end MorphDependencyCacheFixture
"""
NAMES = ["MorphDependencyCacheFixture.left", "MorphDependencyCacheFixture.right"]


class TestLeanDependencyOnlyExtraction(unittest.TestCase):
    def _extract(self, memoize: bool):
        return extract_declarations(
            NAMES,
            REPO_ROOT,
            profile=PROFILE_CORE,
            lean_source=SOURCE,
            value_depth=0,
            include_transitive_deps=True,
            dependency_only=True,
            memoize_transitive_deps=memoize,
            timeout=60,
        )

    def test_shared_dag_memoization_preserves_complete_audit_sets(self) -> None:
        plain = self._extract(False)
        memoized = self._extract(True)
        self.assertTrue(all(item.ok for item in plain + memoized))
        self.assertTrue(all(item.dependency_only for item in memoized))
        self.assertTrue(all(not item.statement_digest and not item.proof_digest for item in memoized))
        self.assertGreater(sum(item.transitive_cache_hits for item in memoized), 0)
        self.assertEqual(
            [
                (item.name, set(item.type_deps), set(item.proof_deps),
                 set(item.transitive_proof_deps), set(item.axioms))
                for item in plain
            ],
            [
                (item.name, set(item.type_deps), set(item.proof_deps),
                 set(item.transitive_proof_deps), set(item.axioms))
                for item in memoized
            ],
        )

    def test_dependency_only_requires_transitive_walk(self) -> None:
        with self.assertRaisesRegex(ValueError, "requires include_transitive_deps"):
            extract_declarations(
                NAMES,
                REPO_ROOT,
                profile=PROFILE_CORE,
                dependency_only=True,
            )


if __name__ == "__main__":
    unittest.main()
