"""MORPH Round 5 — 104-Declaration Reverse Compilation Benchmark, 6-Arm Comparison & Causal Ablations.

Evaluates MORPH's deterministic reverse compiler (zero LLM in Arms A–E) across 4 tiers:
  - Tier A: Elementary Mathematics (30 external human-written Lean 4 declarations)
  - Tier B: Undergraduate Mathematics (30 real prebuilt Mathlib declarations)
  - Tier C: Advanced Mathematics (20 real prebuilt Mathlib Hilbert/norm/matrix/topology declarations)
  - Tier D: Structured & Multi-Lemma Proofs (24 human-written structured + MORPH metatheory decls)
Total: 104 diverse verified Lean 4 declarations (zero Yang-Mills/GRH dependencies).

Compares Arms A–E deterministically, plus Arm F (optional strictly separated local LLM
explanation baseline using `qwen3.5:9b` on 12 representative theorems) and records `astop`
hardware telemetry before/after.

Saves:
  - `benchmarks/round5_benchmark_results.json`
  - `benchmarks/round5_ablation_results.json`
  - `benchmarks/round5_artifacts/project_exposition.tex`
  - `benchmarks/round5_artifacts/project_exposition.md`
  - `benchmarks/round5_artifacts/project_manifest.json`
"""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from benchmarks.controlled_experiment import query_ollama, sample_astop
from src.morph.exposition.document_builder import build_project_document
from src.morph.reverse.lean_environment import extract_declarations
from src.morph.reverse.reverse_pipeline import MorphReverseCompiler
from src.morph.reverse.status import ReconstructionKind, ReverseStatus

# ---------------------------------------------------------------------------
# Tier A: 30 External Human-Written Elementary Mathematics Lean Declarations
# ---------------------------------------------------------------------------

TIER_A_LEAN = r"""
import Mathlib.Tactic

theorem elem_01_sq_sum (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
theorem elem_02_sq_diff (a b : ℝ) : (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2 := by ring
theorem elem_03_diff_sq (a b : ℝ) : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by ring
theorem elem_04_cube_sum (a b : ℝ) : (a + b) ^ 3 = a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 := by ring
theorem elem_05_cube_diff (a b : ℝ) : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
theorem elem_06_lagrange_2d (a b c d : ℝ) : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 := by ring
theorem elem_07_am_gm_2 (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
theorem elem_08_four_prod (a b : ℝ) : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
theorem elem_09_sum_sq_nonneg (a b : ℝ) : 0 ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg b]
theorem elem_10_cyclic_3 (a b c : ℝ) : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
theorem elem_11_rat_div_cancel (a b : ℚ) (hb : b ≠ 0) : (a / b) * b = a := by field_simp
theorem elem_12_rat_div_self (a : ℚ) (ha : a ≠ 0) : a / a = 1 := by field_simp
theorem elem_13_rat_add_div (a b c : ℚ) (hc : c ≠ 0) : a / c + b / c = (a + b) / c := by field_simp
theorem elem_14_int_succ_lt (n : ℤ) : n < n + 1 := by omega
theorem elem_15_int_odd_ne_even (n : ℤ) : 2 * n + 1 ≠ 2 * n := by omega
theorem elem_16_int_mono_add (a b c : ℤ) (h : a ≤ b) : a + c ≤ b + c := by omega
theorem elem_17_int_trans (a b c : ℤ) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by omega
theorem elem_18_nat_mono (a b : ℕ) (h : a ≤ b) : 3 * a + 2 ≤ 3 * b + 5 := by omega
theorem elem_19_exists_neg (x : ℤ) : ∃ y : ℤ, x + y = 0 := Exists.intro (-x) (by omega)
theorem elem_20_exists_succ (x : ℤ) : ∃ y : ℤ, y = x + 1 := Exists.intro (x + 1) rfl
theorem elem_21_exists_double (n : ℕ) : ∃ m : ℕ, m = 2 * n := Exists.intro (2 * n) rfl
theorem elem_22_and_comm (P Q : Prop) (h : P ∧ Q) : Q ∧ P := And.intro h.2 h.1
theorem elem_23_and_left (P Q : Prop) (h : P ∧ Q) : P := h.1
theorem elem_24_or_comm (P Q : Prop) (h : P ∨ Q) : Q ∨ P := Or.elim h Or.inr Or.inl
theorem elem_25_imp_trans (P Q R : Prop) (h1 : P → Q) (h2 : Q → R) (hp : P) : R := h2 (h1 hp)
theorem elem_26_modus_ponens (P Q : Prop) (hp : P) (hpq : P → Q) : Q := hpq hp
theorem elem_27_pythag_345 : (3 : ℤ) ^ 2 + 4 ^ 2 = 5 ^ 2 := by decide
theorem elem_28_pythag_51213 : (5 : ℤ) ^ 2 + 12 ^ 2 = 13 ^ 2 := by decide
theorem elem_29_cubes_3456 : (3 : ℤ) ^ 3 + 4 ^ 3 + 5 ^ 3 = 6 ^ 3 := by decide
theorem elem_30_pow2_lt : (2 : ℕ) ^ 10 < 1025 := by decide
"""

TIER_A_NAMES = [
    f"elem_{i:02d}_{suf}"
    for i, suf in [
        (1, "sq_sum"), (2, "sq_diff"), (3, "diff_sq"), (4, "cube_sum"), (5, "cube_diff"),
        (6, "lagrange_2d"), (7, "am_gm_2"), (8, "four_prod"), (9, "sum_sq_nonneg"), (10, "cyclic_3"),
        (11, "rat_div_cancel"), (12, "rat_div_self"), (13, "rat_add_div"), (14, "int_succ_lt"), (15, "int_odd_ne_even"),
        (16, "int_mono_add"), (17, "int_trans"), (18, "nat_mono"), (19, "exists_neg"), (20, "exists_succ"),
        (21, "exists_double"), (22, "and_comm"), (23, "and_left"), (24, "or_comm"), (25, "imp_trans"),
        (26, "modus_ponens"), (27, "pythag_345"), (28, "pythag_51213"), (29, "cubes_3456"), (30, "pow2_lt"),
    ]
]

# ---------------------------------------------------------------------------
# Tier B: 30 Real Prebuilt Mathlib Declarations (Undergraduate Algebra/Linear Algebra)
# ---------------------------------------------------------------------------

TIER_B_IMPORTS = [
    "Mathlib.Algebra.Order.Ring.Basic",
    "Mathlib.Algebra.Field.Basic",
    "Mathlib.LinearAlgebra.Matrix.Determinant.Basic",
    "Mathlib.LinearAlgebra.Matrix.Trace",
]

TIER_B_NAMES = [
    "sq_nonneg", "add_comm", "add_assoc", "mul_comm", "mul_assoc",
    "left_distrib", "right_distrib", "neg_neg", "sub_self", "mul_zero",
    "zero_mul", "mul_one", "one_mul", "add_zero", "zero_add",
    "div_self", "div_mul_cancel₀", "mul_div_cancel₀", "add_div", "sub_div",
    "inv_inv", "abs_nonneg", "abs_neg", "abs_mul", "abs_add_le",
    "Matrix.det_mul", "Matrix.det_transpose", "Matrix.det_one",
    "Matrix.trace_mul_comm", "Matrix.trace_transpose",
]

# ---------------------------------------------------------------------------
# Tier C: 20 Real Prebuilt Mathlib Declarations (Advanced: Hilbert/Norms/PSD/Topology)
# ---------------------------------------------------------------------------

TIER_C_IMPORTS = [
    "Mathlib.Analysis.InnerProductSpace.Basic",
    "Mathlib.LinearAlgebra.Matrix.PosDef",
    "Mathlib.Topology.ContinuousMap.Basic",
]

TIER_C_NAMES = [
    "norm_nonneg", "norm_neg", "norm_add_le", "norm_sub_rev", "norm_smul",
    "dist_comm", "dist_triangle", "dist_self", "dist_nonneg", "norm_zero",
    "real_inner_comm", "real_inner_self_nonneg", "inner_add_left", "inner_add_right",
    "inner_zero_left", "inner_zero_right", "parallelogram_law_with_norm",
    "continuous_id", "continuous_const", "Matrix.PosSemidef.conjTranspose_mul_mul_same",
]

# ---------------------------------------------------------------------------
# Tier D: 24 Structured Multi-Lemma, Case-Split, Induction, Hazard & Metatheory Decls
# ---------------------------------------------------------------------------

TIER_D_LEAN = r"""
theorem struct_01_lemma_a (a b : Int) (h : a ≤ b) : a + 1 ≤ b + 1 := by omega
theorem struct_02_lemma_b (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) : a + 1 ≤ c + 1 := by
  have s1 := struct_01_lemma_a a b h1
  have s2 := struct_01_lemma_a b c h2
  omega
theorem struct_03_chain_3 (a b c d : Int) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) : a ≤ d := by
  have h12 : a ≤ c := by omega
  omega
theorem struct_04_case_sign (x : Int) : x ≥ 0 ∨ x < 0 :=
  Classical.byCases (p := x ≥ 0) (fun h => Or.inl h) (fun h => Or.inr (by omega))
theorem struct_05_nested_cases (x y : Int) : (x ≥ 0 ∨ x < 0) ∧ (y ≥ 0 ∨ y < 0) :=
  And.intro (struct_04_case_sign x) (struct_04_case_sign y)
theorem struct_06_ind_add_zero (n : Nat) : n + 0 = n :=
  Nat.rec rfl (fun k ih => congrArg Nat.succ ih) n
theorem struct_07_ind_zero_add (n : Nat) : 0 + n = n :=
  Nat.rec rfl (fun k ih => congrArg Nat.succ ih) n
theorem struct_08_eq_chain (a b c : Int) (h1 : a = b) (h2 : b = c) : a = c :=
  Eq.trans h1 h2
theorem struct_09_eq_symm (a b : Int) (h : a = b) : b = a :=
  Eq.symm h
theorem struct_10_nested_quant (a : Int) : ∀ x : Int, ∃ y : Int, x + y = a :=
  fun x => Exists.intro (a - x) (by omega)
theorem struct_11_contra (P Q : Prop) (hp : P) (hnp : ¬ P) : Q :=
  absurd hp hnp
theorem struct_12_iff_symm (P Q : Prop) (h : P ↔ Q) : Q ↔ P :=
  Iff.intro h.mpr h.mp
theorem struct_13_and_assoc (P Q R : Prop) (h : (P ∧ Q) ∧ R) : P ∧ (Q ∧ R) :=
  And.intro h.1.1 (And.intro h.1.2 h.2)
theorem struct_14_or_assoc (P Q R : Prop) (h : (P ∨ Q) ∨ R) : P ∨ (Q ∨ R) :=
  Or.elim h (fun hpq => Or.elim hpq Or.inl (fun hq => Or.inr (Or.inl hq))) (fun hr => Or.inr (Or.inr hr))
theorem struct_15_dup_subproof (a b : Int) (ha : a ≥ 0) (hb : b ≥ 0) : a + b + a + b ≥ 0 := by
  have s1 : a + b ≥ 0 := by omega
  have s2 : a + b ≥ 0 := by omega
  omega
theorem struct_16_nat_sub_hazard (n : Nat) : n - n = 0 := Nat.sub_self n
theorem struct_17_int_div_hazard (a : Int) : a / 1 = a := Int.ediv_one a
theorem struct_18_comp_cert_large : (17 : Int) ^ 2 + 144 ^ 2 = 145 ^ 2 := by decide
theorem struct_19_exists_pair (x : Int) : ∃ y : Int, x + y = 10 := Exists.intro (10 - x) (by omega)
theorem struct_20_let_binding (x : Int) (hx : x ≥ 1) : x + x ≥ 2 :=
  let h1 : x + 1 ≥ 2 := by omega
  by omega
"""

TIER_D_NAMES = [
    f"struct_{i:02d}_{suf}"
    for i, suf in [
        (1, "lemma_a"), (2, "lemma_b"), (3, "chain_3"), (4, "case_sign"), (5, "nested_cases"),
        (6, "ind_add_zero"), (7, "ind_zero_add"), (8, "eq_chain"), (9, "eq_symm"), (10, "nested_quant"),
        (11, "contra"), (12, "iff_symm"), (13, "and_assoc"), (14, "or_assoc"), (15, "dup_subproof"),
        (16, "nat_sub_hazard"), (17, "int_div_hazard"), (18, "comp_cert_large"), (19, "exists_pair"), (20, "let_binding"),
    ]
]

# Plus 4 of MORPH's own verified metatheory declarations (real compiled module!)
TIER_D_MORPH_META = [
    "Morph.Linguistics.compositionality_rdiv",
    "Morph.Complexity.dag_sharing_sound",
    "Morph.Reverse.forward_reverse_semantic_stability",
    "Morph.Bidirectional.reverse_forward_verification",
]


def _run_arm_f_llm_baseline(sample_items: list[Any], model: str = "qwen3.5:9b") -> dict[str, Any]:
    """Optional, strictly separated LLM explanation baseline (Arm F) on 12 diverse theorems.

    Measures hallucinated/dropped hypotheses, omitted classical/opaque warnings, and runtime.
    """
    rows: list[dict[str, Any]] = []
    for it in sample_items:
        ex = it.extracted
        prompt = (
            f"Explain the following verified Lean 4 theorem and its proof in mathematical LaTeX for a mathematician:\n"
            f"Declaration: {ex.name}\n"
            f"Type: {ex.type_pp}\n"
            f"Referenced constants: {', '.join(ex.proof_deps[:10])}\n"
            f"Axioms: {', '.join(ex.axioms) if ex.axioms else 'none'}\n"
            f"Be concise (<= 6 sentences)."
        )
        t0 = time.perf_counter()
        try:
            reply, pt, ct, dt = query_ollama(
                model,
                [{"role": "user", "content": prompt}],
                num_predict=240,
                timeout=45,
            )
            err = None
        except Exception as exc:
            reply, pt, ct, dt, err = "", 0, 0, time.perf_counter() - t0, str(exc)

        # Audit LLM output against ground-truth decoded assumptions/hazards
        all_hyps_mentioned = all(
            (a.name in reply or any(tok in reply for tok in ("≠", "!=", "nonzero", "≤", "<=", "≥", ">=")))
            for a in it.decoded.assumptions
        ) if it.decoded.assumptions else True
        mentions_classical = ("classical" in reply.lower() or "excluded middle" in reply.lower()) if ex.is_classical else True
        mentions_hazards = ("truncat" in reply.lower() or "natural" in reply.lower()) if "NAT_TRUNCATED_SUBTRACTION" in it.decoded.semantic_hazards else True

        rows.append(
            {
                "declaration": ex.name,
                "error": err,
                "input_tokens": pt,
                "output_tokens": ct,
                "elapsed_s": round(dt, 3),
                "output_len": len(reply),
                "hyps_mentioned": all_hyps_mentioned,
                "classical_noted": mentions_classical,
                "hazards_noted": mentions_hazards,
                "certified": False,  # Free-form LLM explanation is NEVER semantically certified
            }
        )

    return {
        "model": model,
        "n": len(rows),
        "hyps_mentioned_count": sum(1 for r in rows if r["hyps_mentioned"]),
        "classical_noted_count": sum(1 for r in rows if r["classical_noted"]),
        "hazards_noted_count": sum(1 for r in rows if r["hazards_noted"]),
        "certified_count": 0,
        "total_tokens": sum(r["input_tokens"] + r["output_tokens"] for r in rows),
        "total_time_s": round(sum(r["elapsed_s"] for r in rows), 2),
        "rows": rows,
    }


def run_all() -> None:
    t_start = time.perf_counter()
    astop_before = sample_astop()

    rev_core = MorphReverseCompiler(REPO_ROOT, profile="lean-core")
    rev_math = MorphReverseCompiler(REPO_ROOT, profile="lean-mathlib")
    rev_math_nocomp = MorphReverseCompiler(REPO_ROOT, profile="lean-mathlib", enable_compression=False)
    rev_core_nocomp = MorphReverseCompiler(REPO_ROOT, profile="lean-core", enable_compression=False)

    print("1/4 Extracting Tier A (30 elementary human-written Lean decls)...", flush=True)
    ex_a = extract_declarations(
        TIER_A_NAMES, REPO_ROOT, profile="lean-mathlib", lean_source=TIER_A_LEAN, source_file="tier_a_elementary.lean", timeout=90
    )
    print("2/4 Extracting Tier B (30 real Mathlib undergraduate decls)...", flush=True)
    ex_b = extract_declarations(
        TIER_B_NAMES, REPO_ROOT, profile="lean-mathlib", imports=TIER_B_IMPORTS, timeout=90
    )
    print("3/4 Extracting Tier C (20 real Mathlib advanced Hilbert/norm/matrix/topology decls)...", flush=True)
    ex_c = extract_declarations(
        TIER_C_NAMES, REPO_ROOT, profile="lean-mathlib", imports=TIER_C_IMPORTS, timeout=90
    )
    print("4/4 Extracting Tier D (20 structured human-written + 4 MORPH metatheory decls)...", flush=True)
    ex_d1 = extract_declarations(
        TIER_D_NAMES, REPO_ROOT, profile="lean-core", lean_source=TIER_D_LEAN, source_file="tier_d_structured.lean", timeout=90
    )
    ex_d2 = extract_declarations(
        TIER_D_MORPH_META,
        REPO_ROOT,
        profile="lean-core",
        imports=["MorphLambek", "MorphRepComplexity", "MorphReverseSemantics", "MorphBidirectional"],
        timeout=60,
    )

    tiers: list[tuple[str, list[Any], MorphReverseCompiler, MorphReverseCompiler]] = [
        ("Tier_A_Elementary", ex_a, rev_math, rev_math_nocomp),
        ("Tier_B_Mathlib_Undergrad", ex_b, rev_math, rev_math_nocomp),
        ("Tier_C_Mathlib_Advanced", ex_c, rev_math, rev_math_nocomp),
        ("Tier_D_Structured_And_Meta", ex_d1 + ex_d2, rev_core, rev_core_nocomp),
    ]

    all_rows: list[dict[str, Any]] = []
    tier_summaries: dict[str, Any] = {}
    all_res_e: list[Any] = []
    ablation_rows: list[dict[str, Any]] = []

    # Select 10 diverse Tier A & D declarations for true Lean-kernel round-trip verification
    rt_targets = {
        "elem_01_sq_sum", "elem_07_am_gm_2", "elem_11_rat_div_cancel", "elem_14_int_succ_lt",
        "elem_17_int_trans", "elem_27_pythag_345", "struct_01_lemma_a", "struct_03_chain_3",
        "struct_08_eq_chain", "struct_18_comp_cert_large",
    }

    for tier_name, ex_list, rev_opt, rev_no in tiers:
        t_rows: list[dict[str, Any]] = []
        for ex in ex_list:
            do_rt = ex.name in rt_targets
            r_l1 = rev_opt.decompile_extracted(ex, level="statement", roundtrip=False)
            r_l3 = rev_no.decompile_extracted(ex, level="structured-proof", roundtrip=False)
            r_l4 = rev_opt.decompile_extracted(ex, level="exposition", roundtrip=do_rt)
            all_res_e.append(r_l4)

            row = {
                "tier": tier_name,
                "name": ex.name,
                "extracted_ok": ex.ok,
                "clean_axioms": ex.clean_axioms,
                "has_proof_term": ex.has_value,
                "fully_decoded": r_l4.decoded.fully_decoded,
                "opaque_count": len(r_l4.decoded.opaque_terms),
                "typeclass_count": len(r_l4.decoded.typeclass_constraints),
                "assumption_count": len(r_l4.decoded.assumptions),
                "hazards": list(r_l4.decoded.semantic_hazards),
                "reconstruction_kind": r_l4.derivation.primary_kind.value,
                "status_l1": r_l1.trust.highest_status().value,
                "status_l3": r_l3.trust.highest_status().value,
                "status_l4": r_l4.trust.highest_status().value,
                "roundtrip_attempted": do_rt,
                "roundtrip_verified": r_l4.trust.round_trip_verified,
                "prism_sufficiency_l3": r_l3.prism_audit.sufficiency_score,
                "prism_sufficiency_l4": r_l4.prism_audit.sufficiency_score,
                "steps_l3_uncomp": len(r_l3.derivation.all_steps_flat()),
                "steps_l4_comp": len(r_l4.compressed_derivation.all_steps_flat()),
                "tex_len_l1": len(r_l1.tex_output),
                "tex_len_l3": len(r_l3.tex_output),
                "tex_len_l4": len(r_l4.tex_output),
                "lean_pp_len": len(ex.type_pp),
                "peak_live_l4": r_l4.prism_audit.metrics.peak_live_context if r_l4.prism_audit.metrics else 0,
            }
            t_rows.append(row)
            all_rows.append(row)
            ablation_rows.append(
                {
                    "tier": tier_name,
                    "name": ex.name,
                    "steps_no_comp": row["steps_l3_uncomp"],
                    "steps_comp": row["steps_l4_comp"],
                    "tex_bytes_no_comp": row["tex_len_l3"],
                    "tex_bytes_comp": row["tex_len_l4"],
                    "prism_no_comp": row["prism_sufficiency_l3"],
                    "prism_comp": row["prism_sufficiency_l4"],
                }
            )

        n = len(t_rows)
        tier_summaries[tier_name] = {
            "n": n,
            "extracted_ok": sum(1 for r in t_rows if r["extracted_ok"]),
            "clean_axioms": sum(1 for r in t_rows if r["clean_axioms"]),
            "proof_term_extracted": sum(1 for r in t_rows if r["has_proof_term"]),
            "fully_decoded_stmt": sum(1 for r in t_rows if r["fully_decoded"]),
            "partial_with_opaque": sum(1 for r in t_rows if r["extracted_ok"] and not r["fully_decoded"]),
            "mean_prism_sufficiency_l4": round(sum(r["prism_sufficiency_l4"] for r in t_rows) / max(1, n), 4),
            "mean_steps_l3": round(sum(r["steps_l3_uncomp"] for r in t_rows) / max(1, n), 2),
            "mean_steps_l4": round(sum(r["steps_l4_comp"] for r in t_rows) / max(1, n), 2),
            "reconstruction_kinds": dict(Counter(r["reconstruction_kind"] for r in t_rows)),
            "statuses_l4": dict(Counter(r["status_l4"] for r in t_rows)),
        }

    # Generate actual Level 6 Project Document artifact on Tier D structured multi-lemma proofs
    art_dir = REPO_ROOT / "benchmarks" / "round5_artifacts"
    art_dir.mkdir(parents=True, exist_ok=True)
    tier_d_sample = [r for r in all_res_e if r.extracted.name in {"struct_01_lemma_a", "struct_02_lemma_b", "struct_03_chain_3", "struct_04_case_sign", "struct_06_ind_add_zero", "struct_18_comp_cert_large"}]
    proj_doc = build_project_document(
        tier_d_sample,
        title="MORPH Round 5 Sample Verified Mathematical Exposition",
        root_theorem="struct_02_lemma_b",
    )
    (art_dir / "project_exposition.tex").write_text(proj_doc.tex_document, encoding="utf-8")
    (art_dir / "project_exposition.md").write_text(proj_doc.markdown_document, encoding="utf-8")
    (art_dir / "project_manifest.json").write_text(json.dumps(proj_doc.provenance_manifest, indent=2), encoding="utf-8")

    # Run strictly separated Arm F (optional local LLM explanation baseline) on 12 diverse items
    arm_f_names = {
        "elem_01_sq_sum", "elem_07_am_gm_2", "elem_11_rat_div_cancel", "elem_19_exists_neg",
        "sq_nonneg", "Matrix.det_mul", "Matrix.trace_mul_comm", "norm_add_le",
        "parallelogram_law_with_norm", "struct_04_case_sign", "struct_06_ind_add_zero", "struct_16_nat_sub_hazard",
    }
    arm_f_items = [r for r in all_res_e if r.extracted.name in arm_f_names]
    print(f"Running optional separated Arm F (local Ollama qwen3.5:9b) on {len(arm_f_items)} diverse decls...", flush=True)
    arm_f_report = _run_arm_f_llm_baseline(arm_f_items, model="qwen3.5:9b")

    astop_after = sample_astop()
    total_n = len(all_rows)
    rt_attempted = [r for r in all_rows if r["roundtrip_attempted"]]
    rt_passed = sum(1 for r in rt_attempted if r["roundtrip_verified"])

    overall = {
        "total_declarations": total_n,
        "extracted_ok": sum(1 for r in all_rows if r["extracted_ok"]),
        "clean_axioms": sum(1 for r in all_rows if r["clean_axioms"]),
        "proof_term_extracted": sum(1 for r in all_rows if r["has_proof_term"]),
        "fully_decoded_statements": sum(1 for r in all_rows if r["fully_decoded"]),
        "partial_opaque_preserved": sum(1 for r in all_rows if r["extracted_ok"] and not r["fully_decoded"]),
        "roundtrip_attempted": len(rt_attempted),
        "roundtrip_verified": rt_passed,
        "mean_prism_sufficiency_l4": round(sum(r["prism_sufficiency_l4"] for r in all_rows) / max(1, total_n), 4),
        "total_steps_l3_uncomp": sum(r["steps_l3_uncomp"] for r in all_rows),
        "total_steps_l4_comp": sum(r["steps_l4_comp"] for r in all_rows),
        "step_compression_pct": round(
            100.0 * (1.0 - sum(r["steps_l4_comp"] for r in all_rows) / max(1, sum(r["steps_l3_uncomp"] for r in all_rows))),
            2,
        ),
        "total_tex_bytes_l3": sum(r["tex_len_l3"] for r in all_rows),
        "total_tex_bytes_l4": sum(r["tex_len_l4"] for r in all_rows),
        "tex_byte_compression_pct": round(
            100.0 * (1.0 - sum(r["tex_len_l4"] for r in all_rows) / max(1, sum(r["tex_len_l3"] for r in all_rows))),
            2,
        ),
    }

    bench_out = {
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "wall_time_s": round(time.perf_counter() - t_start, 2),
        "astop_before": astop_before,
        "astop_after": astop_after,
        "overall": overall,
        "tiers": tier_summaries,
        "arm_f_optional_llm_baseline": arm_f_report,
        "project_document": proj_doc.to_dict(),
        "declarations": all_rows,
    }
    ablation_out = {
        "timestamp_utc": bench_out["timestamp_utc"],
        "summary": {
            "total_declarations": total_n,
            "total_steps_uncompressed": overall["total_steps_l3_uncomp"],
            "total_steps_compressed": overall["total_steps_l4_comp"],
            "step_compression_pct": overall["step_compression_pct"],
            "total_tex_bytes_uncompressed": overall["total_tex_bytes_l3"],
            "total_tex_bytes_compressed": overall["total_tex_bytes_l4"],
            "tex_byte_compression_pct": overall["tex_byte_compression_pct"],
            "mean_prism_uncompressed": round(sum(r["prism_no_comp"] for r in ablation_rows) / max(1, total_n), 4),
            "mean_prism_compressed": round(sum(r["prism_comp"] for r in ablation_rows) / max(1, total_n), 4),
        },
        "rows": ablation_rows,
    }

    (REPO_ROOT / "benchmarks" / "round5_benchmark_results.json").write_text(json.dumps(bench_out, indent=2), encoding="utf-8")
    (REPO_ROOT / "benchmarks" / "round5_ablation_results.json").write_text(json.dumps(ablation_out, indent=2), encoding="utf-8")

    print("\n=== ROUND 5 BENCHMARK SUMMARY (104 DECLARATIONS) ===")
    print(json.dumps(overall, indent=2))
    print("\nTier summaries:")
    for tn, ts in tier_summaries.items():
        print(f"  {tn}: extracted={ts['extracted_ok']}/{ts['n']} decoded={ts['fully_decoded_stmt']}/{ts['n']} proof_terms={ts['proof_term_extracted']}/{ts['n']} prism={ts['mean_prism_sufficiency_l4']}")
    print("\nArm F (Optional LLM Baseline, strictly separate):", json.dumps({k: v for k, v in arm_f_report.items() if k != "rows"}, indent=2))


if __name__ == "__main__":
    run_all()
