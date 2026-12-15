"""Regression checks for the local-only regression case guardrails."""

from __future__ import annotations

import json
import hashlib
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from benchmarks import run_local
from src.morph.diagnostics import DiagnosticSeverity
from src.morph.frontends.discourse_frontend import parse_discourse
from src.morph.frontends.python_frontend import parse_python_proof
from src.morph.frontends.tex_frontend import parse_tex_statement

ROOT = Path(__file__).resolve().parents[1]


class TestLocalBenchmarkPolicy(unittest.TestCase):
    def setUp(self) -> None:
        self.manifest = json.loads((ROOT / "benchmarks/models.json").read_text())

    def test_only_exact_local_model_tags_are_subjects(self) -> None:
        models = self.manifest["models"]
        self.assertEqual({m["tag"] for m in models}, {"qwen3.5:4b", "llama3.1:8b", "qwen3.5:9b"})
        self.assertTrue(all(len(m["digest"]) == 64 for m in models))
        self.assertEqual(run_local.OLLAMA, "http://127.0.0.1:11434")
        self.assertTrue(self.manifest["optional_models"][0]["status"].startswith("not installed"))

    def test_cloud_model_is_rejected_even_with_a_matching_digest(self) -> None:
        model = self.manifest["models"][0]
        tags = {"models": [{"name": model["tag"], "digest": model["digest"], "remote_host": "https://remote.invalid"}]}
        with patch.object(run_local, "request_json", side_effect=[tags, {"models": []}]):
            with self.assertRaisesRegex(RuntimeError, "remote/cloud"):
                run_local.installed_models(self.manifest)

    def test_digest_mismatch_is_rejected(self) -> None:
        model = self.manifest["models"][0]
        tags = {"models": [{"name": model["tag"], "digest": "0" * 64}]}
        with patch.object(run_local, "request_json", side_effect=[tags, {"models": []}]):
            with self.assertRaisesRegex(RuntimeError, "digest mismatch"):
                run_local.installed_models(self.manifest)

    def test_missing_independent_cases_cannot_start_inference(self) -> None:
        proc = subprocess.run(
            [sys.executable, "benchmarks/run_local.py"], cwd=ROOT,
            capture_output=True, text=True, timeout=10,
        )
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("explicitly frozen benchmark suite is required", proc.stderr)

    def test_pilot_status_is_explicitly_development_informed(self) -> None:
        suite = {
            "status": "development_informed_pilot",
            "provenance": "derived from regression fixtures",
        }
        self.assertNotEqual(suite["status"], "independently_frozen")
        self.assertIn("regression fixtures", suite["provenance"])

    def test_higher_sort_target_is_not_a_supported_theorem_proposition(self) -> None:
        case = {"expected_type": "∀ n : Nat, Fin n → Fin n"}
        with patch.object(run_local.subprocess, "run") as run:
            run.return_value.returncode = 1
            run.return_value.stdout = "<stdin>:1:22: error: Type mismatch"
            run.return_value.stderr = ""
            result = run_local.lean_statement_support(case)
        command = run.call_args.kwargs["input"]
        self.assertIn("show Prop from", command)
        self.assertFalse(result["supported"])

    def test_missing_lean_import_is_a_preflight_error(self) -> None:
        case = {"expected_type": "True", "checker_imports": ["Absent"]}
        completed = subprocess.CompletedProcess([], 1, "<stdin>:1:0: error: unknown module prefix 'Absent'", "")
        with patch.object(run_local.subprocess, "run", return_value=completed):
            result = run_local.frontend_support(case, "direct_lean")
        self.assertEqual(result["status"], "preflight_error")
        self.assertEqual(result["category"], "type_elaboration_import_error")

    def test_empty_or_duplicate_case_suite_is_rejected(self) -> None:
        with self.assertRaisesRegex(ValueError, "at least one case"):
            run_local.validate_suite({"status": "development_informed_pilot", "cases": []}, "development_informed_pilot")
        case = {"id": "x", "domain": "logic", "name": "x", "problem": "p", "expected_type": "True", "retrieval": "r"}
        with self.assertRaisesRegex(ValueError, "ids must be unique"):
            run_local.validate_suite(
                {"status": "development_informed_pilot", "cases": [case, case]},
                "development_informed_pilot",
            )

    def test_unprobed_frontend_is_counted_unsupported_without_generation(self) -> None:
        case = {"id": "case-1", "domain": "logic", "problem": "P", "expected_type": "True", "name": "t"}
        model = {"tag": "qwen3.5:4b", "digest": "d"}
        run_local._SUPPORT_CACHE[(case["id"], "morph_tex")] = {
            "supported": False, "status": "unprobed", "category": "no_exact_frontend_probe"
        }
        with patch.object(run_local, "infer", side_effect=AssertionError("unsupported case must not invoke model")):
            record = run_local.evaluate_case(model, case, "morph_tex", self.manifest["sampling"], [case])
        self.assertEqual(record["support_status"], "unprobed")
        self.assertTrue(record["case_in_denominator"])
        self.assertFalse(record["model_proof_generation_attempted"])
        self.assertEqual(record["completion_tokens_total"], 0)

    def test_isolated_mathlib_workspace_acceptance_checks_exact_pin(self) -> None:
        self.assertEqual(run_local.PINNED_MATHLIB_COMMIT, "56a005855ea17e0b0958f73ec801ae140b0a1679")

    def test_frozen_suite_manifest_and_runner_drift_is_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            cases, models, runner, lock = (root / n for n in ("cases", "models", "runner", "lock"))
            cases.write_text("case-set-v1")
            models.write_text("models-v1")
            runner.write_text("runner-v1")
            lock.write_text(json.dumps({
                "cases_sha256": hashlib.sha256(cases.read_bytes()).hexdigest(),
                "models_sha256": hashlib.sha256(models.read_bytes()).hexdigest(),
                "runner_sha256": hashlib.sha256(runner.read_bytes()).hexdigest(),
            }))
            run_local.verify_frozen_inputs(cases, models, runner, lock)
            cases.write_text("mutated-case-set")
            with self.assertRaisesRegex(ValueError, "frozen benchmark inputs changed"):
                run_local.verify_frozen_inputs(cases, models, runner, lock)

    def test_first_and_final_pass_metrics_share_the_same_budget(self) -> None:
        case = {"id": "arith-01", "domain": "arithmetic", "problem": "prove", "expected_type": "True", "name": "pilot"}
        model = {"tag": "qwen3.5:4b", "digest": "d"}
        options = {"max_passes": 2, "temperature": 0.1, "seed": 1, "max_tokens_per_pass": 64,
                   "num_ctx": 8192, "lean_timeout_seconds": 30}
        run_local._SUPPORT_CACHE[(case["id"], "direct_lean")] = {"supported": True, "status": "supported", "category": "supported"}
        observed_options = []
        def fake_infer(_model, _prompt, received_options):
            observed_options.append(dict(received_options))
            return "theorem pilot : True := trivial", 12, 4, 0.25, 1024, 2, 0, 4096, None
        with patch.object(run_local, "infer", side_effect=fake_infer), patch.object(
            run_local, "lean_check", side_effect=[
                {"accepted": False, "elaborated": False, "kernel_verified": False},
                {"accepted": True, "elaborated": True, "kernel_verified": True, "axiom_audit_clean": True},
            ],
        ):
            record = run_local.evaluate_case(model, case, "direct_lean", options, [case])
        self.assertEqual(observed_options, [options, options])
        self.assertFalse(record["first_pass"]["passed"])
        self.assertTrue(record["final_pass"]["passed"])
        self.assertEqual(record["passes_used"], 2)
        self.assertEqual(record["prompt_tokens_total"], 24)
        self.assertEqual(record["completion_tokens_total"], 8)
        self.assertFalse(record["proof_replay_attempted"])
        self.assertFalse(record["morph_independent_synthesis_attempted"])

    def test_output_extraction_rejects_wrong_or_ambiguous_fences(self) -> None:
        self.assertEqual(run_local.extract_source("```lean4\ntheorem pilot : True := trivial\n```", "direct_lean")["source"], "theorem pilot : True := trivial")
        self.assertEqual(run_local.extract_source("```python\ndef pilot(): pass\n```", "direct_lean")["status"], "language_mismatch")
        self.assertEqual(run_local.extract_source("```lean\na\n```\n```lean\nb\n```", "direct_lean")["status"], "ambiguous_fenced_output")

    def test_generated_theorem_name_is_bound_to_case_name(self) -> None:
        self.assertEqual(run_local._generated_declaration("theorem pilot : True := trivial", "pilot"), ("pilot", "resolved"))
        self.assertEqual(run_local._generated_declaration("theorem other : True := trivial", "pilot")[1], "expected_theorem_name_missing")
        self.assertEqual(run_local._generated_declaration("namespace A\ntheorem pilot : True := trivial\nend A", "pilot")[0], "A.pilot")

    def test_exact_expected_type_is_bound_before_generated_source(self) -> None:
        case = {"name": "pilot", "expected_type": "True"}
        with patch.object(run_local.subprocess, "run") as run:
            run.return_value.returncode = 0
            run.return_value.stdout = "pilot does not depend on any axioms"
            run.return_value.stderr = ""
            run_local.lean_check("local macro `True : term => `(False)\ntheorem pilot : False := by", case)
        checker_input = run.call_args.kwargs["input"]
        self.assertLess(checker_input.index("abbrev Expected"), checker_input.index("local macro"))
        self.assertIn("example : MorphBenchmarkGuard.Expected", checker_input)

    def test_retry_contains_previous_source_and_stage(self) -> None:
        case = {"id": "arith-01", "domain": "arithmetic", "problem": "prove", "expected_type": "True", "name": "pilot"}
        model = {"tag": "qwen3.5:4b", "digest": "d"}
        options = {"max_passes": 2, "temperature": 0.1, "seed": 42, "max_tokens_per_pass": 384,
                   "num_ctx": 32768, "request_timeout_seconds": 90, "lean_timeout_seconds": 30}
        prompts = []
        def fake_infer(_model, prompt, _options):
            prompts.append(prompt)
            return "theorem pilot : True := trivial", 10, 5, 0.1, 0, 0, 0, None, None
        run_local._SUPPORT_CACHE[(case["id"], "direct_lean")] = {"supported": True, "status": "supported", "category": "supported"}
        with patch.object(run_local, "infer", side_effect=fake_infer), patch.object(
            run_local, "lean_check", side_effect=[
                {"accepted": False, "error_category": "lean_parse_rejection", "_private_diagnostic": "parse failure"},
                {"accepted": True, "elaborated": True, "kernel_verified": True, "axiom_audit_clean": True},
            ],
        ):
            record = run_local.evaluate_case(model, case, "direct_lean", options, [case])
        self.assertEqual(prompts[0][0]["role"], "system")
        self.assertEqual(prompts[1][-2], {"role": "assistant", "content": "theorem pilot : True := trivial"})
        self.assertIn("Previous extracted source:\ntheorem pilot : True := trivial", prompts[1][-1]["content"])
        self.assertIn("Local verification stage: lean_parse_rejection", prompts[1][-1]["content"])
        self.assertEqual(record["passes_used"], 2)

    def test_suite_marks_controls_and_unprobed_pairs_separately(self) -> None:
        suite = json.loads((ROOT / "benchmarks/pilot_cases_v1.json").read_text())
        self.assertEqual(len(suite["controls"]), 5)
        unprobed = [case for case in suite["cases"] if not case.get("support_probes", {}).get("python")]
        self.assertEqual(len(unprobed), 7)

    def test_prompts_include_frontend_spec_without_target_probe_answer(self) -> None:
        suite = json.loads((ROOT / "benchmarks/pilot_cases_v1.json").read_text())
        case = suite["cases"][1]
        python_messages = run_local.prompt_for(case, "morph_python", suite["cases"])
        discourse_messages = run_local.prompt_for(case, "morph_discourse", suite["cases"])
        tex_messages = run_local.prompt_for(case, "morph_tex", suite["cases"])
        for messages in (python_messages, discourse_messages, tex_messages):
            self.assertEqual(messages[0]["role"], "system")
            self.assertIn("MORPH source language", messages[0]["content"])
            self.assertNotIn(case["support_probes"]["python"], messages[0]["content"] + messages[1]["content"])
        self.assertIn("\\mathbb{R}", python_messages[1]["content"])
        self.assertNotIn("Let a, b in Int.", python_messages[0]["content"])
        self.assertIn("Let a, b in Int.", discourse_messages[0]["content"])
        self.assertIn("Write multiplication", tex_messages[0]["content"])

    def test_lean_prompts_use_exact_lean_statement_and_shared_imports(self) -> None:
        suite = json.loads((ROOT / "benchmarks/pilot_cases_v1.json").read_text())
        case = suite["cases"][1]
        direct = run_local.prompt_for(case, "direct_lean", suite["cases"])
        assisted = run_local.prompt_for(case, "search_assisted_lean", suite["cases"])
        self.assertEqual(direct[0], assisted[0])
        self.assertIn(case["checker_imports"][0], direct[0]["content"])
        self.assertIn(case["expected_type"], direct[1]["content"])
        self.assertNotIn(case["statement_source"], direct[1]["content"])
        self.assertNotIn(case["retrieval"], direct[1]["content"])
        self.assertIn(case["retrieval"], assisted[1]["content"])

    def test_prompt_examples_parse_in_their_own_frontend(self) -> None:
        suite = json.loads((ROOT / "benchmarks/pilot_cases_v1.json").read_text())
        parsers = {"python": parse_python_proof, "morph": parse_discourse, "tex": parse_tex_statement}
        for arm, fence in (("morph_python", "python"), ("morph_discourse", "morph"), ("morph_tex", "tex")):
            with self.subTest(arm=arm):
                prompt = run_local.prompt_for(suite["cases"][1], arm, suite["cases"])[0]["content"]
                example = prompt.split(f"```{fence}\n", 1)[1].split("```", 1)[0]
                parsed = parsers[fence](example)
                self.assertIsNotNone(parsed.theorem)
                self.assertFalse([d for d in parsed.diagnostics if d.severity == DiagnosticSeverity.ERROR])

    def test_first_lean_error_controls_failure_stage(self) -> None:
        output = "<stdin>:7:2: error: unknown tactic\n<stdin>:8:50: error: Type mismatch"
        self.assertEqual(run_local._lean_failure_stage(output, 8), "lean_elaboration_or_kernel_rejection")
        self.assertEqual(run_local._lean_failure_stage("<stdin>:8:50: error: Type mismatch", 8), "exact_statement_mismatch")
        self.assertEqual(run_local._lean_failure_stage("<stdin>:1:0: error: unknown module prefix 'Foo'"), "lean_import_rejection")

    def test_historical_inference_budget_is_frozen(self) -> None:
        sampling = self.manifest["sampling"]
        self.assertEqual((sampling["temperature"], sampling["seed"], sampling["max_tokens_per_pass"], sampling["max_passes"]), (0.1, 42, 384, 2))
        self.assertEqual(sampling["num_ctx"], 32768)
        self.assertEqual(sampling["request_timeout_seconds"], 90)
        self.assertEqual(sampling["lean_timeout_seconds"], 45)

    def test_direct_and_hint_lean_share_the_same_target_preflight(self) -> None:
        case = {"id": "x", "domain": "logic", "problem": "p", "expected_type": "True", "name": "pilot"}
        with patch.object(run_local, "frontend_support", return_value={
            "supported": True, "status": "supported", "category": "supported"
        }) as probe:
            cache, seconds = run_local.prepare_support([case], ["direct_lean", "search_assisted_lean"])
        probe.assert_called_once_with(case, "direct_lean")
        self.assertFalse(cache[("x", "direct_lean")]["preflight_reused"])
        self.assertTrue(cache[("x", "search_assisted_lean")]["preflight_reused"])
        self.assertEqual(cache[("x", "search_assisted_lean")]["preflight_seconds"], 0.0)
        self.assertEqual(seconds["search_assisted_lean"], 0.0)

    def test_direct_and_hint_control_share_the_exact_verifier_result(self) -> None:
        case = {"id": "x", "name": "pilot", "expected_type": "True"}
        controls = [
            {"case_id": "x", "arm": "direct_lean", "source": "theorem pilot : True := trivial"},
            {"case_id": "x", "arm": "search_assisted_lean", "source": "theorem pilot : True := trivial"},
        ]
        with patch.object(run_local, "lean_check", return_value={"accepted": True}) as check:
            result = run_local.run_control({"cases": [case], "controls": controls}, {"lean_timeout_seconds": 45})
        check.assert_called_once()
        self.assertEqual(result["accepted"], 2)
        self.assertEqual(result["results"][1]["verification_reused_from"], "direct_lean")


if __name__ == "__main__":
    unittest.main()
