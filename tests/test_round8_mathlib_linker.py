"""Round 8 M4 regression suite: environment-backed Mathlib semantic linker.

Covers OB-R6-03 closure mechanisms:

1. Persistent v2 index build/meta honesty (versioned key, theorem count,
   unsafe-name skips counted, row/row-count consistency).
2. Exact-name resolution outside the legacy curated domains, via the index
   fast path plus exact-module verification (`env_index` retrieval source).
3. No fabrication: invented names never resolve through lookup, verification,
   search, or description.
4. Index rescue: verification under legacy-only imports succeeds through the
   indexed declaring module even when the legacy import set cannot reach it.
5. Round-2 search ranking compatibility (Matrix.det_mul top-ranked, arity
   propagated from the index).
6. `describe_theorem` honesty markers for retrieved and unknown theorems.
7. Core profile unchanged: no index, static registry resolution.
8. `MORPH_NO_ENV_INDEX=1` disables the index without breaking the legacy path.
9. Key-versioned invalidation: `key_for` reacts to toolchain/commit changes
   without any rebuild.
10. Metrics instrumentation (load and search wall times).
11. End-to-end: Cauchy-Schwarz via `by_theorem` compiles to PROVED with the
    exact-module import emitted and clean kernel axioms.

Suite-time note: this suite loads the persistent index from its disk cache
(~1-2 s per process; a one-time ~80 s build happens only if the cache is
absent). The end-to-end case adds one Lean elaboration/verification run.
"""

from __future__ import annotations

import os
import unittest
from pathlib import Path

from src.morph.diagnostics import ProofStatus
from src.morph.env_config import (
    PROFILE_CORE,
    PROFILE_MATHLIB,
    LeanEnvironmentInfo,
    discover_mathlib_workspace,
    resolve_environment,
)
from src.morph.passes.env_index import TheoremIndex
from src.morph.passes.linker import EnvironmentLinker, LinkerQuery
from src.morph.pipeline import MorphCompiler

REPO_ROOT = Path(__file__).resolve().parents[1]

_MATHLIB_READY = discover_mathlib_workspace(REPO_ROOT) is not None


@unittest.skipUnless(_MATHLIB_READY, "prebuilt local Mathlib workspace unavailable")
class TestRound8EnvIndexMathlib(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.ml_compiler = MorphCompiler(REPO_ROOT, profile=PROFILE_MATHLIB)
        cls.reg = cls.ml_compiler.registry
        cls.linker = cls.reg.linker
        cls.idx = cls.linker.get_index()

    # ------------------------------------------------------------ index meta

    def test_index_built_with_versioned_key_and_honest_counts(self) -> None:
        self.assertIsNotNone(self.idx, "persistent theorem index failed to load/build")
        meta = self.idx.meta
        self.assertEqual(meta.schema_version, 2)
        self.assertTrue(meta.key.startswith("v2|"))
        self.assertIn(meta.lean_toolchain, meta.key)
        self.assertTrue(meta.mathlib_commit and meta.mathlib_commit in meta.key)
        self.assertEqual(self.idx.n_rows, meta.theorems_indexed)
        self.assertGreater(meta.theorems_indexed, 500_000)
        self.assertGreater(meta.rows_skipped_unsafe_name, 0)
        self.assertGreater(meta.constants_scanned, meta.theorems_indexed)
        self.assertEqual(meta.rows_malformed, 0)
        self.assertGreater(meta.modules, 10_000)
        self.assertEqual(len(meta.tsv_sha256), 64)
        self.assertGreater(meta.gz_bytes, 0)
        self.assertGreater(meta.build_wall_ms, 0)

    def test_exact_lookup_returns_environment_rows(self) -> None:
        row = self.idx.lookup("Matrix.det_mul")
        self.assertIsNotNone(row)
        self.assertEqual(row.name, "Matrix.det_mul")
        self.assertEqual(row.relation, "=")
        self.assertGreaterEqual(row.arity, 2)
        self.assertIn("Matrix", row.module)
        self.assertIn("abs_real_inner_le_norm", self.idx)
        self.assertNotIn("Matrix.definitely_not_a_real_theorem", self.idx)

    def test_metrics_are_instrumented(self) -> None:
        self.assertGreater(self.idx.load_wall_ms, 0.0)
        self.linker.search_candidates(
            LinkerQuery(concepts=("det_mul",), relation="=", namespaces=("Matrix",))
        )
        self.assertGreaterEqual(self.idx.n_searches, 1)
        self.assertGreater(self.idx.last_search_ms, 0.0)

    def test_key_versioning_detects_toolchain_and_commit_changes(self) -> None:
        env = self.reg.env_info
        self.assertEqual(TheoremIndex.key_for(env), self.idx.meta.key)
        mutated_commit = LeanEnvironmentInfo(
            profile=env.profile,
            workspace_dir=env.workspace_dir,
            lean_toolchain=env.lean_toolchain,
            mathlib_available=True,
            mathlib_dir=env.mathlib_dir,
            mathlib_commit="0" * 40,
        )
        mutated_toolchain = LeanEnvironmentInfo(
            profile=env.profile,
            workspace_dir=env.workspace_dir,
            lean_toolchain="leanprover/lean4:v0.0.0",
            mathlib_available=True,
            mathlib_dir=env.mathlib_dir,
            mathlib_commit=env.mathlib_commit,
        )
        self.assertNotEqual(TheoremIndex.key_for(mutated_commit), self.idx.meta.key)
        self.assertNotEqual(TheoremIndex.key_for(mutated_toolchain), self.idx.meta.key)
        self.assertNotEqual(
            TheoremIndex.dir_for(mutated_commit, REPO_ROOT / ".morph_cache"),
            TheoremIndex.dir_for(env, REPO_ROOT / ".morph_cache"),
        )

    # ------------------------------------------------------- resolution path

    def test_registry_resolves_index_only_theorem_outside_legacy_domains(self) -> None:
        entry = self.reg.resolve("abs_real_inner_le_norm")
        self.assertIsNotNone(entry)
        self.assertEqual(entry.lean_name, "abs_real_inner_le_norm")
        self.assertEqual(entry.retrieval_source, "env_index")
        self.assertEqual(entry.module, "Mathlib.Analysis.InnerProductSpace.Basic")
        self.assertEqual(entry.arity, 2)
        self.assertTrue(entry.verified_in_env)
        self.assertIn("≤", entry.description)

    def test_sq_nonneg_resolves_with_declaring_module(self) -> None:
        entry = self.reg.resolve("sq_nonneg")
        self.assertIsNotNone(entry)
        self.assertEqual(entry.lean_name, "sq_nonneg")
        self.assertNotEqual(entry.module, "MorphRuntime")
        self.assertEqual(entry.retrieval_source, "env_index")

    def test_unknown_and_fabricated_names_never_resolve(self) -> None:
        self.assertIsNone(self.reg.resolve("am_gm_two"))
        self.assertIsNone(self.reg.resolve("Matrix.totally_fake_fabricated_theorem_xyz"))
        self.assertIsNone(
            self.reg.resolve("abs_real_inner_le_norm_fabricated_counterexample")
        )
        self.assertIsNone(
            self.linker.verify_declaration_exists(
                "Matrix.totally_fake_fabricated_theorem_xyz",
                ("Mathlib.LinearAlgebra.Matrix.Determinant.Basic",),
            )
        )

    def test_verify_rescues_under_legacy_only_imports(self) -> None:
        # The legacy import set (Real.Basic) cannot elaborate the theorem;
        # the index records its declaring module, which verification uses.
        cand = self.linker.verify_declaration_exists(
            "abs_real_inner_le_norm", ("Mathlib.Data.Real.Basic",)
        )
        self.assertIsNotNone(cand)
        self.assertEqual(cand.lean_name, "abs_real_inner_le_norm")
        self.assertEqual(cand.import_module, "Mathlib.Analysis.InnerProductSpace.Basic")
        self.assertEqual(cand.arity, 2)
        self.assertTrue(cand.verified_in_env)
        self.assertTrue(cand.signature)

    def test_round2_ranking_compat_and_arity_propagation(self) -> None:
        cands = self.linker.search_candidates(
            LinkerQuery(
                concepts=("det_mul",),
                relation="=",
                namespaces=("Matrix",),
                imports=("Mathlib.LinearAlgebra.Matrix.Determinant.Basic",),
            )
        )
        self.assertTrue(cands)
        top = cands[0]
        self.assertEqual(top.lean_name, "Matrix.det_mul")
        self.assertGreater(top.score, 0.0)
        self.assertEqual(top.arity, 2)
        self.assertTrue(top.verified_in_env)
        self.assertTrue(top.signature)
        for cand in cands:
            self.assertTrue(cand.verified_in_env)

    def test_describe_theorem_reports_honest_retrieval_markers(self) -> None:
        desc = self.reg.describe_theorem("abs_real_inner_le_norm")
        self.assertIn("EXACT THEOREM RETRIEVAL", desc)
        self.assertIn("did not construct", desc)
        self.assertIn("Mathlib.Analysis.InnerProductSpace.Basic", desc)
        self.assertIn("Kernel axioms", desc)
        self.assertIn("Classical.choice", desc)
        unknown = self.reg.describe_theorem("no_such_thing_xyz")
        self.assertIn("UNKNOWN THEOREM", unknown)
        self.assertIn("will not fabricate", unknown)

    def test_concept_fallback_uses_index_module(self) -> None:
        found = self.reg.resolve_concept_in_env("det_mul")
        self.assertEqual(len(found), 1)
        cand = found[0]
        self.assertEqual(cand.lean_name, "Matrix.det_mul")
        self.assertEqual(cand.import_module, "Mathlib.LinearAlgebra.Matrix.Determinant.Basic")
        self.assertEqual(cand.arity, 2)
        self.assertTrue(cand.verified_in_env)


@unittest.skipUnless(_MATHLIB_READY, "prebuilt local Mathlib workspace unavailable")
class TestRound8EnvIndexEndToEnd(unittest.TestCase):
    def test_cauchy_schwarz_via_index_compiles_and_verifies(self) -> None:
        compiler = MorphCompiler(REPO_ROOT, profile=PROFILE_MATHLIB)
        out_lean = Path("/tmp") / "r8_m4_test_cauchy_schwarz.lean"
        res = compiler.compile_and_verify(
            proof_source=(
                "def morph_r8_test_cs(x: InnerSpace, y: InnerSpace) -> Prop:\n"
                "    h = by_theorem(\"abs_real_inner_le_norm\", x, y,"
                " proves=(abs(inner(x, y)) <= norm(x) * norm(y)))\n"
                "    return abs(inner(x, y)) <= norm(x) * norm(y)\n"
            ),
            proof_frontend="python",
            proof_filename="r8_m4_test_cs.py",
            verify=True,
            out_lean_path=out_lean,
        )
        self.assertEqual(res.status, ProofStatus.PROVED)
        self.assertTrue(res.trust_stages.kernel_verified)
        self.assertTrue(res.trust_stages.semantically_certified)
        self.assertIsNotNone(res.axiom_audit)
        self.assertTrue(res.axiom_audit.clean)
        self.assertTrue(out_lean.exists())
        lean_text = out_lean.read_text(encoding="utf-8")
        self.assertIn("import Mathlib.Analysis.InnerProductSpace.Basic", lean_text)
        self.assertIn("exact abs_real_inner_le_norm", lean_text)


class TestRound8EnvIndexCoreProfileAndToggle(unittest.TestCase):
    def test_core_profile_has_no_index_and_static_resolution(self) -> None:
        core_compiler = MorphCompiler(REPO_ROOT, profile=PROFILE_CORE)
        self.assertIsNone(core_compiler.registry.linker.get_index())
        entry = core_compiler.registry.resolve("sq_nonneg")
        self.assertIsNotNone(entry)
        self.assertEqual(entry.lean_name, "Morph.sq_nonneg")
        self.assertEqual(entry.retrieval_source, "static")

    def test_no_env_index_toggle_disables_index(self) -> None:
        env_info = resolve_environment(REPO_ROOT, profile=PROFILE_MATHLIB)
        if not env_info.mathlib_available:
            self.skipTest("mathlib unavailable")
        previous = os.environ.get("MORPH_NO_ENV_INDEX")
        os.environ["MORPH_NO_ENV_INDEX"] = "1"
        try:
            linker = EnvironmentLinker(env_info, cache_dir=REPO_ROOT / ".morph_cache")
            self.assertIsNone(linker.get_index())
        finally:
            if previous is None:
                del os.environ["MORPH_NO_ENV_INDEX"]
            else:
                os.environ["MORPH_NO_ENV_INDEX"] = previous


if __name__ == "__main__":
    unittest.main(verbosity=2)
