#!/usr/bin/env python3
"""Verify hashes, privacy sanitization, and aggregate metrics for MORPH's public reproducibility package.

Usage:
    python3 benchmarks/verify_reproducibility.py
"""
from __future__ import annotations

import collections
import hashlib
import json
import math
import pathlib
import re
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
REPRO_DIR = REPO_ROOT / "benchmarks" / "reproducibility"
MANIFEST_PATH = REPRO_DIR / "manifest.json"

FORBIDDEN_PATTERNS = [
    (r"/Users/\w+", "local macOS user path"),
    (r"/home/\w+", "local Linux user path"),
    (r"/private" + r"/tmp", "local temporary path"),
    (r"expanded_benchmark_private", "private benchmark dir"),
    (r"BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY", "private key material"),
]


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def exact_mcnemar_two_sided(b: int, c: int) -> float:
    n = b + c
    if n == 0:
        return 1.0
    k = min(b, c)
    tail = sum(math.comb(n, i) for i in range(k + 1)) / (2 ** n)
    return min(1.0, 2.0 * tail)


def verify_manifest_and_privacy() -> list[dict]:
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    artifacts = manifest["artifacts"]
    assert len(artifacts) == 18, f"Expected 18 artifacts, found {len(artifacts)}"

    for entry in artifacts:
        rel = entry["path"]
        fp = REPO_ROOT / rel
        assert fp.exists(), f"Missing artifact: {rel}"
        actual_sha = sha256_file(fp)
        assert actual_sha == entry["public_sha256"], (
            f"SHA-256 mismatch for {rel}: expected {entry['public_sha256']}, got {actual_sha}"
        )
        if not entry["sanitized"]:
            assert entry["original_sha256"] == entry["public_sha256"], (
                f"Unsanitized artifact {rel} has differing original/public hashes"
            )
        else:
            assert entry["original_sha256"] != entry["public_sha256"], (
                f"Sanitized artifact {rel} has identical original/public hashes"
            )
            assert entry["redactions"], f"Sanitized artifact {rel} missing redaction list"

        text = fp.read_text(encoding="utf-8")
        for pat, label in FORBIDDEN_PATTERNS:
            assert not re.search(pat, text), f"Forbidden pattern ({label}) found in {rel}"

    return artifacts


def verify_140_and_14_suites() -> None:
    s140 = json.loads((REPRO_DIR / "suite_140" / "cases_v1.json").read_text(encoding="utf-8"))
    assert s140["suite_id"] == "morph-expanded-140-v1"
    assert len(s140["cases"]) == 140
    by_domain = collections.Counter(c["domain"] for c in s140["cases"])
    assert len(by_domain) == 7 and all(v == 20 for v in by_domain.values()), dict(by_domain)

    s14 = json.loads((REPRO_DIR / "targeted_14" / "cases_v1.json").read_text(encoding="utf-8"))
    assert s14["suite_id"] == "morph-expanded-140-v1-common-support-14"
    assert len(s14["cases"]) == 14
    ids_140 = {c["id"] for c in s140["cases"]}
    assert all(c["id"] in ids_140 for c in s14["cases"])


def _count_pass(records: list[dict], arm: str, model: str | None = None) -> tuple[int, int, int]:
    sub = [r for r in records if r["arm"] == arm and (model is None or r["model"] == model)]
    first = sum(1 for r in sub if r["first_pass"].get("accepted"))
    final = sum(1 for r in sub if r["final_pass"].get("accepted"))
    return first, final, len(sub)


def verify_210_and_126_llm_results() -> None:
    r210 = json.loads((REPRO_DIR / "targeted_14" / "results_14_common.json").read_text(encoding="utf-8"))
    r126 = json.loads(
        (REPRO_DIR / "targeted_14_specfix_v2" / "results_14_morph_specfix_v2.json").read_text(encoding="utf-8")
    )
    assert len(r210["records"]) == 210
    assert len(r126["records"]) == 126
    assert r210["results_sha256"] == "e4875b9d41aecb87f0551171b7c4c61bb8e8583e841de00599b41c29b1b47cf7"
    assert r126["results_sha256"] == "c6bda21e5d4584f3c0c330e78979dd391c0205b4c1524d1110716f82d3822138"

    # Pooled common-support (n=42 per arm)
    assert _count_pass(r210["records"], "direct_lean") == (3, 9, 42)
    assert _count_pass(r210["records"], "search_assisted_lean") == (13, 16, 42)
    assert _count_pass(r210["records"], "morph_python") == (8, 12, 42)
    assert _count_pass(r210["records"], "morph_discourse") == (17, 18, 42)
    assert _count_pass(r210["records"], "morph_tex") == (5, 8, 42)

    assert _count_pass(r126["records"], "morph_python") == (20, 25, 42)
    assert _count_pass(r126["records"], "morph_discourse") == (21, 21, 42)
    assert _count_pass(r126["records"], "morph_tex") == (5, 8, 42)

    # Per-model final pass counts (n=14 each)
    expected_per_model = {
        ("llama3.1:8b", "morph_python"): (0, 5),
        ("llama3.1:8b", "morph_discourse"): (0, 1),
        ("llama3.1:8b", "morph_tex"): (1, 1),
        ("qwen3.5:4b", "morph_python"): (4, 11),
        ("qwen3.5:4b", "morph_discourse"): (11, 11),
        ("qwen3.5:4b", "morph_tex"): (3, 3),
        ("qwen3.5:9b", "morph_python"): (8, 9),
        ("qwen3.5:9b", "morph_discourse"): (7, 9),
        ("qwen3.5:9b", "morph_tex"): (4, 4),
    }
    for (model, arm), (exp_pre, exp_post) in expected_per_model.items():
        _, pre_fin, n1 = _count_pass(r210["records"], arm, model)
        _, post_fin, n2 = _count_pass(r126["records"], arm, model)
        assert (pre_fin, n1) == (exp_pre, 14), f"Pre mismatch for {model}/{arm}: {(pre_fin, n1)}"
        assert (post_fin, n2) == (exp_post, 14), f"Post mismatch for {model}/{arm}: {(post_fin, n2)}"

    # Paired exact McNemar per model (non-repeated n=14)
    pre_idx = {(r["model"], r["arm"], r["case_id"]): bool(r["final_pass"].get("accepted")) for r in r210["records"]}
    post_idx = {(r["model"], r["arm"], r["case_id"]): bool(r["final_pass"].get("accepted")) for r in r126["records"]}
    for model, exp_b, exp_c, exp_p in [
        ("llama3.1:8b", 5, 0, 0.0625),
        ("qwen3.5:4b", 7, 0, 0.015625),
        ("qwen3.5:9b", 3, 2, 1.0),
    ]:
        b = sum(1 for (m, a, cid), post_ok in post_idx.items() if m == model and a == "morph_python" and not pre_idx[(m, a, cid)] and post_ok)
        c = sum(1 for (m, a, cid), post_ok in post_idx.items() if m == model and a == "morph_python" and pre_idx[(m, a, cid)] and not post_ok)
        assert (b, c) == (exp_b, exp_c), f"McNemar mismatch for {model}: {(b, c)}"
        assert abs(exact_mcnemar_two_sided(b, c) - exp_p) < 1e-9


def verify_llama_rca() -> None:
    rca = json.loads((REPRO_DIR / "llama_rca" / "rca_results_v1.json").read_text(encoding="utf-8"))
    s = rca["summary"]
    assert (s["H_morph_python"]["n"], s["H_morph_python"]["P_old_pass"], s["H_morph_python"]["P_new_pass"]) == (7, 4, 1)
    assert (s["H_morph_discourse"]["n"], s["H_morph_discourse"]["P_old_pass"], s["H_morph_discourse"]["P_new_pass"]) == (5, 2, 1)
    assert (s["N14_morph_python"]["n"], s["N14_morph_python"]["P_old_pass"], s["N14_morph_python"]["P_new_pass"]) == (14, 5, 0)
    assert (s["N14_morph_discourse"]["n"], s["N14_morph_discourse"]["P_old_pass"], s["N14_morph_discourse"]["P_new_pass"]) == (14, 5, 0)


def verify_theory_ablations() -> None:
    abc = json.loads(
        (REPRO_DIR / "theory_ablations" / "results_ABC.sanitized.json").read_text(encoding="utf-8")
    )
    de = json.loads((REPRO_DIR / "theory_ablations" / "results_DE.json").read_text(encoding="utf-8"))
    v2 = json.loads(
        (REPRO_DIR / "theory_ablations" / "results_v2_and_heldout.json").read_text(encoding="utf-8")
    )

    # Family A v1 valid: 0/6 pre-theory -> 1/6 v1 -> 4/6 v2 (2 non-Nat.succ_pos Fin proofs stay fail-closed)
    pre_a = sum(1 for x in abc["family_A_valid"] if x["arms"]["pre_theory_baseline"].get("wire_accepted"))
    v1_a = sum(1 for x in abc["family_A_valid"] if x["arms"]["current_full"].get("wire_accepted"))
    assert (pre_a, v1_a) == (0, 1), (pre_a, v1_a)

    # Family A v1 negative: 0/6 false acceptances
    v1_neg_fa = sum(1 for x in abc["family_A_negative"] if x["arms"]["current_full"].get("wire_accepted"))
    assert v1_neg_fa == 0

    # Family A v2 rerun: 4/6 valid, 0/6 negative false acceptances
    v2_a = sum(1 for x in v2["v1_family_A_valid"] if x["arms"]["current_full"].get("wire_accepted"))
    v2_neg_fa = sum(1 for x in v2["v1_family_A_negative"] if x["arms"]["current_full"].get("wire_accepted"))
    assert (v2_a, v2_neg_fa) == (4, 0), (v2_a, v2_neg_fa)

    # Held-out v2 wire: 4/4 valid, 0/3 negative false acceptances
    ho_a = sum(1 for x in v2["heldout_v2_wire_valid"] if x["arms"]["current_full"].get("wire_accepted"))
    ho_neg_fa = sum(1 for x in v2["heldout_v2_wire_negative"] if x["current_full"].get("wire_accepted"))
    assert (ho_a, ho_neg_fa) == (4, 0), (ho_a, ho_neg_fa)

    # Family C DAG scaling: 0/5 pre-theory, 3/5 v1 depth-16, 5/5 v2 bounded depth-64
    c_pre = sum(1 for x in abc["family_C_scaling"] if x["arms"]["pre_theory_baseline"].get("kernel_verified"))
    c_v1 = sum(1 for x in abc["family_C_scaling"] if x["arms"]["current_full"].get("kernel_verified"))
    c_v2 = sum(1 for x in v2["v1_family_C_scaling_bounded"] if x["arms"]["current_full"].get("kernel_verified"))
    assert (c_pre, c_v1, c_v2) == (0, 3, 5), (c_pre, c_v1, c_v2)

    # Historical exact-v2 reproduction (zero regression)
    h = de["historical_exact_v2"]
    assert h["round3/candidate/llama3.1_8b"]["final_exact"] == 14
    assert h["round3/candidate/qwen3.5_9b"]["final_exact"] == 29
    assert h["round4/candidate/llama3.1_8b"]["final_exact"] == 4
    assert h["round4/candidate/qwen3.5_9b"]["final_exact"] == 14


def verify_historical_exact_v2_240() -> None:
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    data = json.loads((REPRO_DIR / "historical_exact_v2" / "summary_240.json").read_text(encoding="utf-8"))
    recs = data["records"]
    assert len(recs) == 240
    passing = [r for r in recs if r["final_exact"]]
    assert len(passing) == 122
    for r in passing:
        assert r["matched_type"] is True
        assert r["statement_preserved"] is True
        assert r["kernel_reported"] is True
        assert r["stage"] == "exact_kernel_axioms_verified"
        assert r["exit_code"] == 0
        assert isinstance(r["axioms"], list) and set(r["axioms"]).issubset(allowed)


def main() -> int:
    artifacts = verify_manifest_and_privacy()
    verify_140_and_14_suites()
    verify_210_and_126_llm_results()
    verify_llama_rca()
    verify_theory_ablations()
    verify_historical_exact_v2_240()
    sanitized_count = sum(1 for a in artifacts if a["sanitized"])
    verbatim_count = len(artifacts) - sanitized_count
    print(
        f"REPRODUCIBILITY VERIFICATION PASSED: {len(artifacts)} artifacts "
        f"({verbatim_count} byte-identical originals, {sanitized_count} path-redacted sanitized copies), "
        f"0 privacy/path violations, all aggregate counts & exact McNemar p-values verified."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
