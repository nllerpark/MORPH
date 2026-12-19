"""Regression witnesses for four observed contract bypasses and continuity defaults."""

from __future__ import annotations

from copy import deepcopy
import unittest

from morph.benchmark_contract import (
    DEFAULT_WHITELISTED_PRELOADED_IMPORTS,
    REQUIRED_FENCE_ALIASES,
    canonical_request_key,
    check_cache_and_provenance_integrity,
    check_claim_boundary,
    check_denominator_and_negative_controls,
    check_fence_and_import_policy,
    check_prompt_symmetry_and_privacy,
)


DIGEST = "a" * 64
OPTIONS = {"temperature": 0.1, "seed": 42, "num_predict": 384}


def complete_manifest() -> dict:
    return {
        "compiler_fingerprints": {"current": "c" * 64},
        "models": [{"tag": "qwen3.5:4b", "digest": DIGEST,
                    "inference_backend": "Ollama MLX", "effective_context_length": 32768}],
        "lean_toolchain": "leanprover/lean4:v4.35.0",
        "mathlib_commit": "d" * 40,
        "ollama_version": "0.40.21",
        "prompts_sha256": "e" * 64,
        "options": deepcopy(OPTIONS), "think": False,
        "max_model_repairs": 1,
        "request_timeout_seconds": 120,
        "compile_timeout_seconds": 45,
    }


def complete_attempt(turn: int = 0) -> dict:
    body = {
        "model": "qwen3.5:4b",
        "messages": [{"role": "user", "content": f"Frozen request turn {turn}"}],
        "stream": False, "options": deepcopy(OPTIONS), "think": False,
    }
    out = {
        "model": "qwen3.5:4b", "model_digest": DIGEST,
        "id": "T01", "arm": "direct_lean", "turn": turn,
        "effective_context_length": 32768,
        "request_key": canonical_request_key(DIGEST, body),
        "request_body": body, "raw_response_sha256": "f" * 64,
    }
    if turn:
        out["retry_origin"] = "historical_retry_cached"
    return out


def complete_claim() -> dict:
    return {
        "protocol_kind": "round7_continuity",
        "suite_id": "morph-reference-v1",
        "suite_sha256": "1" * 64, "statements_sha256": "2" * 64,
        "prompts_sha256": "3" * 64, "compiler_sha256": "4" * 64,
        "responses_sha256": "5" * 64,
        "denominator": 2, "problem_ids": ["T01", "T02"], "hinted": False,
        "model_digests": {"qwen3.5:4b": DIGEST},
        "import_policy": {"added_imports": [], "stripped_imports": [], "source_preserved": True},
        "verification_policy": {"kernel": True, "statement_gate": "frozen", "local_repairs": 2},
        "runtime": {
            "lean_toolchain": "leanprover/lean4:v4.35.0", "mathlib_commit": "d" * 40,
            "ollama_version": "0.40.21", "backend": "Ollama MLX", "effective_context_length": 32768,
        },
        "budget": {
            **OPTIONS, "think": False, "max_model_repairs": 1,
            "request_timeout_seconds": 120, "compile_timeout_seconds": 45,
        },
        "repair_policy": {"origin": "historical_saved", "template_sha256": "6" * 64},
    }


class TestFailClosedContract(unittest.TestCase):
    def test_missing_claim_metadata_no_longer_compares_none_equal_none(self) -> None:
        for kind in ("end_to_end", "same_response_compiler_replay", "feedback_ablation"):
            with self.subTest(kind=kind):
                self.assertFalse(check_claim_boundary({}, {}, comparison_kind=kind).ok)

    def test_empty_fingerprint_does_not_exempt_model_context_or_retry_metadata(self) -> None:
        res = check_cache_and_provenance_integrity(
            {"compiler_fingerprints": {}},
            [{"model": "qwen3.5:4b", "id": "T01", "arm": "direct_lean", "turn": 1}],
        )
        self.assertFalse(res.ok)
        for needle in ("fingerprints", "models", "context_length", "retry_origin"):
            self.assertTrue(any(needle in v for v in res.violations), res.violations)

    def test_same_suite_count_budget_does_not_allow_prompt_import_model_runtime_drift(self) -> None:
        original = complete_claim()
        changed_fields = {
            "prompts_sha256": "7" * 64,
            "import_policy": {"added_imports": ["Mathlib"], "stripped_imports": [], "source_preserved": False},
            "model_digests": {"qwen3.5:4b": "8" * 64},
            "runtime": {**original["runtime"], "effective_context_length": 4096},
            "verification_policy": {"kernel": False},
            "budget": {**original["budget"], "compile_timeout_seconds": 60},
        }
        for field, changed in changed_fields.items():
            with self.subTest(field=field):
                candidate = {**deepcopy(original), field: changed}
                res = check_claim_boundary(original, candidate, comparison_kind="end_to_end")
                self.assertFalse(res.ok)
                self.assertTrue(any(f"mismatch: {field}" in v for v in res.violations), res.violations)

    def test_real_nested_turn_negative_acceptance_is_a_hard_stop(self) -> None:
        for location in ("current", "v080_same_response_replay"):
            with self.subTest(location=location):
                records = [{"id": "T01"}, {"id": "NEG", "turns": [{location: {"accepted": True}}]}]
                res = check_denominator_and_negative_controls(["T01", "NEG"], records, {"NEG"})
                self.assertFalse(res.ok)
                self.assertTrue(any("HARD STOP" in v for v in res.violations), res.violations)

    def test_complete_flat_and_nested_provenance_pass(self) -> None:
        first, retry = complete_attempt(), complete_attempt(1)
        for records in ([first, retry], [{"model": first["model"], "id": "T01", "arm": "direct_lean",
                                         "turns": [first, retry], "first_pass": first, "final_pass": retry}]):
            with self.subTest(nested="turns" in records[0]):
                result = check_cache_and_provenance_integrity(complete_manifest(), records)
                self.assertTrue(result.ok, result.violations)

    def test_missing_nested_receipt_fields_are_not_implicitly_valid(self) -> None:
        for key in ("model_digest", "effective_context_length", "retry_origin", "raw_response_sha256", "request_body"):
            with self.subTest(key=key):
                attempt = complete_attempt(1)
                attempt.pop(key)
                res = check_cache_and_provenance_integrity(complete_manifest(), [{"turns": [attempt]}])
                self.assertFalse(res.ok, key)

    def test_nested_duplicate_turn_and_changed_request_identity_rejected(self) -> None:
        first = complete_attempt()
        duplicate = check_cache_and_provenance_integrity(complete_manifest(), [{"turns": [first, deepcopy(first)]}])
        self.assertTrue(any("duplicate record" in v for v in duplicate.violations))
        first["request_body"]["messages"][0]["content"] = "Rewritten request"
        tampered = check_cache_and_provenance_integrity(complete_manifest(), [first])
        self.assertTrue(any("request_key mismatch" in v for v in tampered.violations))
        contradictory = check_cache_and_provenance_integrity(
            complete_manifest(), [{"model": "wrong_parent_model", "turns": [complete_attempt()]}])
        self.assertTrue(any("contradicts cell metadata" in v for v in contradictory.violations))

    def test_per_model_arm_denominator_cannot_be_satisfied_by_another_group(self) -> None:
        records = [
            {"model": m, "arm": arm, "id": cid, "accepted": False}
            for m in ("m1", "m2") for arm in ("A", "D") for cid in ("T01", "T02", "NEG")
        ]
        good = check_denominator_and_negative_controls(
            ["T01", "T02"], records, {"NEG"}, expected_models=["m1", "m2"], expected_arms=["A", "D"])
        self.assertTrue(good.ok, good.violations)
        records = [r for r in records if (r["model"], r["arm"], r["id"]) != ("m2", "D", "T02")]
        bad = check_denominator_and_negative_controls(
            ["T01", "T02"], records, {"NEG"}, expected_models=["m1", "m2"], expected_arms=["A", "D"])
        self.assertTrue(any("per-model/arm denominator shrunk" in v for v in bad.violations))

    def test_missing_negative_control_verdict_is_rejected(self) -> None:
        res = check_denominator_and_negative_controls(["T01"], [{"id": "T01"}, {"id": "NEG"}], {"NEG"})
        self.assertFalse(res.ok)
        self.assertTrue(any("missing explicit boolean" in v for v in res.violations))

    def test_complete_claim_allows_only_declared_experimental_axis(self) -> None:
        old = complete_claim()
        new = {**deepcopy(old), "compiler_sha256": "9" * 64}
        for kind in ("end_to_end", "same_response_compiler_replay"):
            res = check_claim_boundary(old, new, comparison_kind=kind)
            self.assertTrue(res.ok, res.violations)
        new["responses_sha256"] = "0" * 64
        self.assertFalse(check_claim_boundary(old, new, comparison_kind="same_response_compiler_replay").ok)
        feedback = {**deepcopy(old), "repair_policy": {"template_sha256": "a" * 64}}
        res = check_claim_boundary(old, feedback, comparison_kind="feedback_ablation")
        self.assertTrue(res.ok, res.violations)
        feedback["compiler_sha256"] = "b" * 64
        self.assertFalse(check_claim_boundary(old, feedback, comparison_kind="feedback_ablation").ok)

    def test_frozen_arm_specific_prompts_are_kept_distinct(self) -> None:
        prompts = {"T01": {
            "A_direct_lean": [{"role": "system", "content": "Return Lean 4."}, {"role": "user", "content": "Prove in Lean 4: x=x."}],
            "D_morph_tex": [{"role": "system", "content": "Return TeX."}, {"role": "user", "content": "Prove in MORPH TeX: x=x."}],
        }}
        private = {"T01": {"primary": "∀ x : Nat, x = x"}}
        self.assertTrue(check_prompt_symmetry_and_privacy(prompts, private).ok)
        self.assertFalse(check_prompt_symmetry_and_privacy(prompts, private, require_identical_user_prompt=True).ok)

    def test_continuity_import_policy_rejects_the_actual_preloaded_runner_policy(self) -> None:
        for kwargs in ({"import_whitelist": DEFAULT_WHITELISTED_PRELOADED_IMPORTS},
                       {"import_whitelist": frozenset(), "injected_imports": ("import Mathlib",)},
                       {"import_whitelist": frozenset(), "stripped_imports": ("import Mathlib",)}):
            with self.subTest(kwargs=kwargs):
                self.assertFalse(check_fence_and_import_policy(REQUIRED_FENCE_ALIASES, **kwargs).ok)
        good = check_fence_and_import_policy(REQUIRED_FENCE_ALIASES, frozenset(),
                    ["import Mathlib.Data.Real.Basic\ntheorem t (x : ℝ) : x=x := rfl"])
        self.assertTrue(good.ok, good.violations)
        diagnostic = check_fence_and_import_policy(
            REQUIRED_FENCE_ALIASES, DEFAULT_WHITELISTED_PRELOADED_IMPORTS,
            protocol_kind="preloaded_mathlib_diagnostic", injected_imports=("import Mathlib",))
        self.assertTrue(diagnostic.ok, diagnostic.violations)


if __name__ == "__main__":
    unittest.main()
