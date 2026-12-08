"""Benchmark reporting regression tests (public erratum, 2026-12-09).

Covers the repaired reporting path of benchmarks/scripts/report_benchmarks.py:

1. The single documented 95% Wilson score interval definition (canonical
   benchmarks/controlled_experiment.py::wilson_ci_95) with reference values
   0/10 -> [0.0, 27.8], 1/40 -> [0.4, 12.9], 20/40 -> [35.2, 64.8],
   40/40 -> [91.2, 100.0], an independent from-scratch formula anchor, and
   boundary/unit-consistency over a full k/n grid.
2. Explicit failure on invalid denominators and out-of-range counts
   (ValueError); no silent [0.0, 0.0] fallback anywhere in the source.
3. Published docs/SMALL_MODEL_RESULTS.md and README: no degenerate integer
   "[0-0]" CI renderings, every rendered interval an ordered pair within
   [0, 100], the frozen qwen3.5:9b 20/40 rows showing [35.2-64.8], and the
   dated correction notes present.
4. Post-hoc complementarity: synthetic contingency computation, and an
   independent reconstruction of the qwen3.5:9b Arm B/E kernel-verified
   success sets from the frozen baseline_full raw records, matched against
   the published section (8/12/12/8; union 32/40 labeled as a post-hoc
   oracle union, never as a demonstrated routing rate).
5. `report_benchmarks.py --check` exits 0.
"""

from __future__ import annotations

import importlib.util
import json
import re
import subprocess
import sys
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
SCRIPT = REPO / "benchmarks" / "scripts" / "report_benchmarks.py"
DOC_PATH = REPO / "docs" / "SMALL_MODEL_RESULTS.md"
README_PATH = REPO / "README.md"
ROWS_PATH = REPO / "benchmarks" / "results" / "round07" / "baseline" / "runs" / "baseline_full" / "rows.jsonl"


def _load_report_module():
    spec = importlib.util.spec_from_file_location("morph_report_benchmarks", SCRIPT)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


RB = _load_report_module()
DOC = DOC_PATH.read_text(encoding="utf-8")
README = README_PATH.read_text(encoding="utf-8")


class WilsonCIValues(unittest.TestCase):
    def test_reference_values(self):
        self.assertEqual(RB._wilson(0, 10), [0.0, 27.8])
        self.assertEqual(RB._wilson(1, 40), [0.4, 12.9])
        self.assertEqual(RB._wilson(20, 40), [35.2, 64.8])
        self.assertEqual(RB._wilson(40, 40), [91.2, 100.0])

    def test_independent_formula_anchor(self):
        # Recomputed from the Wilson score formula from scratch; the 0.05
        # delta absorbs double-rounding differences (canonical rounds the
        # fraction to 4 decimals before the percent conversion).
        z = 1.959963984540054
        for k, n in ((20, 40), (0, 10), (1, 40), (40, 40)):
            p = k / n
            denom = 1.0 + z * z / n
            center = (p + z * z / (2.0 * n)) / denom
            half = z * ((p * (1.0 - p) + z * z / (4.0 * n)) / n) ** 0.5 / denom
            lo = round(max(0.0, center - half) * 100, 1)
            hi = round(min(1.0, center + half) * 100, 1)
            got = RB._wilson(k, n)
            self.assertAlmostEqual(got[0], lo, delta=0.05, msg=f"k={k} n={n} lower")
            self.assertAlmostEqual(got[1], hi, delta=0.05, msg=f"k={k} n={n} upper")

    def test_canonical_definition_consistency(self):
        ce = RB._canonical_stats()
        for n in (10, 40):
            for k in range(0, n + 1):
                lo, hi = ce.wilson_ci_95(k, n)
                self.assertEqual(
                    RB._wilson(k, n),
                    [round(100.0 * lo, 1), round(100.0 * hi, 1)],
                    msg=f"k={k} n={n}",
                )

    def test_invalid_denominators_raise(self):
        for n in (0, -1, -40):
            with self.assertRaises(ValueError):
                RB._wilson(0, n)

    def test_invalid_counts_raise(self):
        for k, n in ((-1, 40), (41, 40), (100, 10)):
            with self.assertRaises(ValueError):
                RB._wilson(k, n)

    def test_no_silent_fallback_in_source(self):
        src = SCRIPT.read_text(encoding="utf-8")
        self.assertNotIn("[0.0, 0.0]", src)
        self.assertNotIn("or [0.0", src)


class PublishedReportIntegrity(unittest.TestCase):
    def test_no_degenerate_ci_renderings(self):
        # The old defect rendered "(50% [0-0])": integer percent plus an
        # integer interval. The repaired report always uses one decimal.
        bad = re.findall(r"\(\d+% \[\d+\u2013\d+\]\)", DOC)
        self.assertEqual(bad, [], f"degenerate CI renderings still present: {bad[:3]}")

    def test_all_rendered_intervals_valid(self):
        found = 0
        for m in re.finditer(r"\[(\d+\.\d)\u2013(\d+\.\d)\]", DOC):
            found += 1
            lo, hi = float(m.group(1)), float(m.group(2))
            self.assertGreaterEqual(lo, 0.0)
            self.assertLessEqual(hi, 100.0)
            self.assertLessEqual(lo, hi)
        self.assertGreater(found, 20, "expected many rendered intervals")

    def test_frozen_qwen9b_rows(self):
        self.assertIn(
            "| `qwen3.5:9b` | B_assisted_lean | 20/40 (50.0% [35.2\u201364.8]) | 20/40 | 0/40 | 15/40 |",
            DOC,
        )
        self.assertIn(
            "| `qwen3.5:9b` | E_morph_discourse | 20/40 (50.0% [35.2\u201364.8]) | 20/40 | 20/40 | 9/40 |",
            DOC,
        )

    def test_pilot_zero_row_interval(self):
        self.assertIn("0/10 (0.0% [0.0\u201327.8])", DOC)

    def test_correction_notes_present(self):
        self.assertIn("### Correction note (2026-12-09)", DOC)
        self.assertIn("**Correction (2026-12-09):**", README)


class ComplementaritySynthetic(unittest.TestCase):
    def test_counts_and_labels(self):
        run = {
            "models": {"qwen3.5:9b": {"n": 4, "arms": {
                "B_assisted_lean": {"n": 4, "verified_k": 3, "comparable_k": 3, "certified_k": 0,
                                    "first_pass_k": 2, "total_tokens": 100, "attempts": 3,
                                    "inference_s": 1.0, "compile_s": 2.0, "failures": {}},
                "E_morph_discourse": {"n": 4, "verified_k": 2, "comparable_k": 2, "certified_k": 2,
                                      "first_pass_k": 1, "total_tokens": 200, "attempts": 4,
                                      "inference_s": 3.0, "compile_s": 4.0, "failures": {}},
            }}},
            "verified_ids": {"qwen3.5:9b": {"B_assisted_lean": ["T01", "T02", "T03"],
                                            "E_morph_discourse": ["T03", "T04"]}},
            "families": {"T01": "f1", "T02": "f1", "T03": "f2", "T04": "f2"},
        }
        text = "\n".join(RB.complementarity_section("synthetic", run))
        self.assertIn("| B succeeds | 1 | 2 |", text)
        self.assertIn("| B fails | 1 | 0 |", text)
        self.assertIn("Union: **4/4** (100.0%", text)
        self.assertIn("E success: 2/4 (50.0%, 95% Wilson [15.0\u201385.0])", text)
        self.assertIn("B success: 3/4 (75.0%, 95% Wilson [30.1\u201395.4])", text)
        self.assertIn("post-hoc oracle union", text)
        self.assertIn("not** an experimentally demonstrated adaptive-routing success rate", text)


class ComplementarityFromRawRecords(unittest.TestCase):
    """Independent reconstruction from the frozen baseline_full rows."""

    def test_qwen9b_success_sets_and_published_section(self):
        rows = [
            json.loads(line)
            for line in ROWS_PATH.read_text(encoding="utf-8").splitlines()
            if line.strip()
        ]
        bset = {
            r["id"] for r in rows
            if r["model"] == "qwen3.5:9b" and r["arm"] == "B_assisted_lean"
            and r["outcome"]["verified"]
        }
        eset = {
            r["id"] for r in rows
            if r["model"] == "qwen3.5:9b" and r["arm"] == "E_morph_discourse"
            and r["outcome"]["verified"]
        }
        both, bonly, eonly = bset & eset, bset - eset, eset - bset
        union = bset | eset
        # Erratum verification targets (frozen records, reconstructed
        # independently on 2026-12-09): B 20/40, E 20/40, 8/12/12/8, 32/40.
        self.assertEqual((len(bset), len(eset)), (20, 20))
        self.assertEqual((len(both), len(bonly), len(eonly)), (8, 12, 12))
        self.assertEqual(len(union), 32)
        self.assertEqual(40 - len(union), 8)
        # The published section must match this reconstruction exactly.
        self.assertIn(f"| B succeeds | {len(both)} | {len(bonly)} |", DOC)
        self.assertIn(f"| B fails | {len(eonly)} | {40 - len(union)} |", DOC)
        self.assertIn(
            f"- Intersection: {len(both)}/40. B-only success: {len(bonly)}/40. "
            f"E-only success: {len(eonly)}/40. Neither: {40 - len(union)}/40.",
            DOC,
        )
        self.assertIn("Union: **32/40** (80.0%, 95% Wilson [65.2\u201389.5])", DOC)
        self.assertIn(
            "No claim is made here of 80% operational performance",
            DOC,
        )


class CheckMode(unittest.TestCase):
    def test_check_exits_zero(self):
        proc = subprocess.run(
            [sys.executable, str(SCRIPT), "--check"],
            capture_output=True, text=True, cwd=str(REPO),
        )
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("All schema and consistency checks passed", proc.stdout)


if __name__ == "__main__":
    unittest.main()
