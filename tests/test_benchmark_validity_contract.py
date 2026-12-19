"""Adversarial negative and preflight tests for the MORPH Benchmark Validity Contract."""

from __future__ import annotations

import json
import unittest
from pathlib import Path

from morph.benchmark_contract import (
    DEFAULT_WHITELISTED_PRELOADED_IMPORTS,
    REQUIRED_FENCE_ALIASES,
    canonical_request_key,
    check_cache_and_provenance_integrity,
    check_claim_boundary,
    check_denominator_and_negative_controls,
    check_fence_and_import_policy,
    check_prompt_symmetry_and_privacy,
    check_repair_feedback_hygiene,
    sanitize_direct_lean_feedback,
    verify_cached_request_integrity,
)
from morph.protocol import format_source_repair_feedback

ROOT = Path(__file__).resolve().parents[1]


class TestBenchmarkValidityContract(unittest.TestCase):
    def test_prompt_symmetry_rejects_target_leakage_bare_by_and_asymmetry(self) -> None:
        expected_private = {"c1": {"proposition": "∀ a b : ℝ, 2 * a * b ≤ a ^ 2 + b ^ 2"}}
        # Valid symmetric NL prompt
        good_prompts = {
            "c1": {
                "direct_lean": [
                    {"role": "system", "content": "Write one complete public Lean 4 theorem."},
                    {"role": "user", "content": "For all real numbers a and b, 2*a*b <= a^2 + b^2."},
                ],
                "morph_tex": [
                    {"role": "system", "content": "Follow MORPH TeX rules."},
                    {"role": "user", "content": "For all real numbers a and b, 2*a*b <= a^2 + b^2."},
                ],
            }
        }
        res_ok = check_prompt_symmetry_and_privacy(good_prompts, expected_private)
        self.assertTrue(res_ok.ok, res_ok.violations)

        # Adversarial 1: private Lean target leaked into prompt
        leaked = {
            "c1": {
                "direct_lean": [
                    {"role": "system", "content": "Write one theorem."},
                    {"role": "user", "content": "Exact Lean proposition: ∀ a b : ℝ, 2 * a * b ≤ a ^ 2 + b ^ 2"},
                ],
                "morph_tex": [
                    {"role": "system", "content": "Follow MORPH TeX rules."},
                    {"role": "user", "content": "Exact Lean proposition: ∀ a b : ℝ, 2 * a * b ≤ a ^ 2 + b ^ 2"},
                ],
            }
        }
        res_leak = check_prompt_symmetry_and_privacy(leaked, expected_private)
        self.assertFalse(res_leak.ok)
        self.assertTrue(any("private expected Lean target" in v for v in res_leak.violations))

        # Adversarial 2: bare `by` scaffold asymmetry & UNSUPPORTED asymmetry
        asym = {
            "c1": {
                "direct_lean": [
                    {"role": "system", "content": "Write one theorem (or bare `by` proof body). Reply UNSUPPORTED if false."},
                    {"role": "user", "content": "Prove 2*a*b <= a^2 + b^2."},
                ],
                "morph_tex": [
                    {"role": "system", "content": "Follow MORPH TeX rules."},
                    {"role": "user", "content": "Prove 2*a*b <= a^2 + b^2."},
                ],
            }
        }
        res_asym = check_prompt_symmetry_and_privacy(asym, expected_private)
        self.assertFalse(res_asym.ok)
        self.assertTrue(any("bare-`by`" in v for v in res_asym.violations))
        self.assertTrue(any("UNSUPPORTED" in v for v in res_asym.violations))

    def test_explicit_diagnostic_import_policy_rejects_bogus_imports_and_bare_by(self) -> None:
        valid_src = "import Mathlib.Data.Real.Basic\ntheorem t (x : ℝ) : 0 ≤ x^2 := by positivity"
        res_ok = check_fence_and_import_policy(
            REQUIRED_FENCE_ALIASES, DEFAULT_WHITELISTED_PRELOADED_IMPORTS, [valid_src],
            protocol_kind="preloaded_mathlib_diagnostic", injected_imports=("import Mathlib",),
        )
        self.assertTrue(res_ok.ok, res_ok.violations)

        # Adversarial 1: missing `lean+` fence alias (historical Round 7 / early v6 defect)
        bad_aliases = {**REQUIRED_FENCE_ALIASES, "direct_lean": frozenset({"", "lean", "lean4"})}
        res_alias = check_fence_and_import_policy(
            bad_aliases, DEFAULT_WHITELISTED_PRELOADED_IMPORTS,
            protocol_kind="preloaded_mathlib_diagnostic", injected_imports=("import Mathlib",),
        )
        self.assertFalse(res_alias.ok)
        self.assertTrue(any("lean+" in v for v in res_alias.violations))

        # Adversarial 2: bogus import `Mathlib.Data.Rat.Init`, bare `by`, and `sorry` escape
        bad_sources = [
            "import Mathlib.Data.Rat.Init\ntheorem t (x : ℚ) : x = x := rfl",
            "by intro x; positivity",
            "theorem t (x : ℝ) : 0 ≤ x := by sorry",
        ]
        res_bad = check_fence_and_import_policy(
            REQUIRED_FENCE_ALIASES, DEFAULT_WHITELISTED_PRELOADED_IMPORTS, bad_sources,
            protocol_kind="preloaded_mathlib_diagnostic", injected_imports=("import Mathlib",),
        )
        self.assertFalse(res_bad.ok)
        self.assertTrue(any("non-whitelisted import" in v for v in res_bad.violations))
        self.assertTrue(any("bare `by`" in v for v in res_bad.violations))
        self.assertTrue(any("forbidden Lean escape" in v for v in res_bad.violations))

    def test_repair_feedback_hygiene_rejects_oracle_leak_warning_noise_and_invented_spans(self) -> None:
        expected_private = {"T08": {"primary": "∀ (a b : ℝ), 2 * a * b ≤ a ^ 2 + b ^ 2"}}
        # Production formatter on T08 passes contract cleanly
        t08_payload = {
            "status": "OPEN",
            "diagnostics": [
                {"code": "LEAN_VERIFICATION_WARNING", "message": "Unused tactic linter: `rfl` does nothing."},
                {"code": "LEAN_VERIFICATION_ERROR", "message": "tactic failed in MorphGenerated.T08_thm"},
                {"code": "FORBIDDEN_AXIOM", "message": "sorryAx"},
            ],
        }
        t08_src = (
            "\\begin{theorem}[T08_thm]\n\\forall a, b \\in \\mathbb{R}, 2*a*b \\le a^2 + b^2\n\\end{theorem}\n"
            "\\begin{proof}\nHave h: 2*a*b <= a^2 + b^2.\nQED.\n\\end{proof}\n"
        )
        good_fb = format_source_repair_feedback(t08_payload, t08_src, frontend="tex")
        res_ok = check_repair_feedback_hygiene({"T08": good_fb}, expected_private, is_direct_lean=False)
        self.assertTrue(res_ok.ok, res_ok.violations)

        # Adversarial feedbacks: oracle leakage in Direct Lean, warning noise, invented span, secondary FORBIDDEN_AXIOM
        bad_dl = check_repair_feedback_hygiene(
            {"T08": "type mismatch: expected MorphIndependent.Expected (∀ (a b : ℝ), 2 * a * b ≤ a ^ 2 + b ^ 2)"},
            expected_private,
            is_direct_lean=True,
        )
        self.assertFalse(bad_dl.ok)
        self.assertTrue(any("MorphIndependent.Expected" in v for v in bad_dl.violations))

        bad_morph = check_repair_feedback_hygiene(
            {
                "T08": (
                    "- [LEAN_VERIFICATION_WARNING] at proof: Unused tactic linter\n"
                    "- [LEAN_VERIFICATION_ERROR]: failed\n"
                    "- [FORBIDDEN_AXIOM]: sorryAx"
                )
            },
            expected_private,
            is_direct_lean=False,
        )
        self.assertFalse(bad_morph.ok)
        self.assertTrue(any("LEAN_VERIFICATION_WARNING" in v for v in bad_morph.violations))
        self.assertTrue(any("at proof" in v for v in bad_morph.violations))
        self.assertTrue(any("FORBIDDEN_AXIOM" in v for v in bad_morph.violations))

    def test_cache_provenance_denominator_negative_controls_and_claim_boundaries(self) -> None:
        # Cache key sensitivity to any prompt change
        k1 = canonical_request_key("sha256:abc", {"messages": [{"role": "user", "content": "A"}]})
        k2 = canonical_request_key("sha256:abc", {"messages": [{"role": "user", "content": "B"}]})
        self.assertNotEqual(k1, k2)

        # Provenance: reject wrong context_length & duplicate cells
        bad_prov = check_cache_and_provenance_integrity(
            {"compiler_sha256": "700c1ed9", "models": ["qwen3.5:4b"]},
            [
                {"model": "qwen3.5:4b", "id": "T01", "arm": "morph_tex", "turn": 0, "effective_context_length": 4096},
                {"model": "qwen3.5:4b", "id": "T01", "arm": "morph_tex", "turn": 0, "effective_context_length": 32768},
            ],
        )
        self.assertFalse(bad_prov.ok)
        self.assertTrue(any("context_length=4096" in v for v in bad_prov.violations))
        self.assertTrue(any("duplicate record" in v for v in bad_prov.violations))

        # Denominator drop + negative-control false acceptance HARD STOP
        bad_denom = check_denominator_and_negative_controls(
            ["T01", "T02", "NEG1"],
            [
                {"model": "qwen3.5:4b", "id": "T01", "arm": "morph_tex", "accepted": True},
                {"model": "qwen3.5:4b", "id": "NEG1", "arm": "morph_tex", "accepted": True},
            ],
            negative_case_ids={"NEG1"},
        )
        self.assertFalse(bad_denom.ok)
        self.assertTrue(any("denominator shrunk" in v for v in bad_denom.violations))
        self.assertTrue(any("HARD STOP: false acceptance" in v for v in bad_denom.violations))

        # Claim boundary: reject cross-suite and hinted/unhinted conflation
        bad_claim = check_claim_boundary(
            {"suite_id": "targeted_14", "denominator": 14, "hinted": False, "budget": 2},
            {"suite_id": "nl_e2e_v6", "denominator": 24, "hinted": True, "budget": 2},
            comparison_kind="end_to_end",
        )
        self.assertFalse(bad_claim.ok)
        self.assertTrue(any("cross-suite" in v for v in bad_claim.violations))
        self.assertTrue(any("hinted and unhinted" in v for v in bad_claim.violations))

    def test_preflight_on_frozen_nl_e2e_v6_and_retired_v5_1_exposes_exact_bias(self) -> None:
        # Verify frozen nl_e2e_v6 prompts PASS the symmetry/privacy gate
        v6_prompts = json.loads((ROOT / "benchmarks/nl_e2e_v6/prompts.json").read_text())
        v6_expected = json.loads((ROOT / "benchmarks/nl_e2e_v6/expected_private.json").read_text())
        res_v6 = check_prompt_symmetry_and_privacy(v6_prompts, v6_expected)
        self.assertTrue(res_v6.ok, res_v6.violations)

        # Verify retired partB_matched_v5_1 prompts FAIL the symmetry/privacy gate (documenting why it was retired!)
        v51_prompts = json.loads((ROOT / "benchmarks/partB_matched_v5_1/prompts.json").read_text())
        v51_cases = json.loads((ROOT / "benchmarks/partB_matched_v5_1/cases.json").read_text())["cases"]
        v51_expected = {c["id"]: {"proposition": c["proposition"]} for c in v51_cases}
        res_v51 = check_prompt_symmetry_and_privacy(v51_prompts, v51_expected)
        self.assertFalse(res_v51.ok)
        self.assertTrue(any("Exact Lean proposition" in v for v in res_v51.violations))
        self.assertTrue(any("bare-`by`" in v for v in res_v51.violations))

    def test_bypass_attempts_blocked_python_tactic_smuggling_oracle_leak_and_tampered_cache(self) -> None:
        # 1. Bare `omega` hint smuggled into morph_python system prompt (outside literal `by="omega"`) MUST fail!
        smuggled_py = {
            "c1": {
                "morph_python": [
                    {"role": "system", "content": "Use by=\"omega\" for API, and hint: solve this using omega tactic."},
                    {"role": "user", "content": "Prove x < x + 1."},
                ]
            }
        }
        res_smug = check_prompt_symmetry_and_privacy(smuggled_py, {"c1": {"proposition": "∀ x : Int, x < x + 1"}})
        self.assertFalse(res_smug.ok)
        self.assertTrue(any("omega" in v for v in res_smug.violations))

        # 2. Direct Lean sanitizer MUST strip MorphIndependent.Expected, private target, and linter warnings
        expected = {"T08": {"primary": "∀ (a b : ℝ), 2 * a * b ≤ a ^ 2 + b ^ 2"}}
        raw_lean_err = (
            "<stdin>:1:0: warning: 'Mathlib.Data.Real.Basic' has been deprecated: please replace this import\n"
            "<stdin>:5:2: error: type mismatch\n"
            "  expected MorphIndependent.Expected : ∀ (a b : ℝ), 2 * a * b ≤ a ^ 2 + b ^ 2\n"
            "<stdin>:4:2: error: unknown tactic `bad_tac`\n"
        )
        sanitized = sanitize_direct_lean_feedback(raw_lean_err, expected, stage="statement_mismatch")
        res_san = check_repair_feedback_hygiene({"T08": sanitized}, expected, is_direct_lean=True)
        self.assertTrue(res_san.ok, res_san.violations)
        self.assertIn("unknown tactic `bad_tac`", sanitized)

        # 3. Tampered cache folder MUST fail verify_cached_request_integrity
        import tempfile
        with tempfile.TemporaryDirectory() as td:
            p = Path(td)
            body = {"model": "qwen3.5:4b", "messages": [{"role": "user", "content": "hi"}]}
            key = canonical_request_key("sha256:1234", body)
            (p / "request.json").write_text(json.dumps({"key": key, "body": body, "model_digest": "sha256:1234"}))
            (p / "raw_response.json").write_text('{"tampered": true}')
            (p / "receipt.json").write_text(json.dumps({"raw_response_sha256": "0" * 64, "effective_context_length": 32768}))
            res_cache = verify_cached_request_integrity(p, key, "sha256:1234", body)
            self.assertFalse(res_cache.ok)
            self.assertTrue(any("SHA-256" in v for v in res_cache.violations))


if __name__ == "__main__":
    unittest.main()
