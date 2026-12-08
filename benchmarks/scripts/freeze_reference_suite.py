"""Freeze MORPH reference benchmark suite v1 (policy sections 3-4).

Deterministically extracts the frozen problem set from the existing general
THEOREMS_40 definition (benchmarks/controlled_experiment.py) and records the
exact prompt templates, controls, repair protocol, and verification/certification
criteria used by the Round 6 pilot (the most recent generation protocol).

No new mathematics is invented here: the problems are the historical general
benchmark problems, frozen verbatim. Re-running this script reproduces the
suite JSON byte-for-byte (given identical source definitions).
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(REPO_ROOT / "benchmarks"))

from controlled_experiment import FORBIDDEN_PROMPT_LEAKS, THEOREMS_40  # noqa: E402
from round4_experiment import COMPACT_DISCOURSE_SPEC  # noqa: E402
from src.morph.information.semantic_compression import COMPACT_MORPH_SPEC  # noqa: E402

OUT = REPO_ROOT / "benchmarks" / "frozen" / "reference_suite_v1.json"

# Exact system prompts, verbatim from benchmarks/round6_local_model_pilot.py
# (Arms A/B/C) and benchmarks/controlled_experiment.py (assisted-lean wording,
# Round 3 Arm C / Round 4 Arm B lineage).
SYS_A = (
    "Write a complete, verified Lean 4 theorem and proof. "
    "Do NOT use `sorry`, `admit`, or custom `axiom` declarations. "
    "Output ONLY a ```lean ... ``` code block."
)
SYS_B_ASSISTED = (
    "Write a complete, verified Lean 4 theorem and proof using the provided Mathlib/Lean "
    "retrieval hints. Do NOT use `sorry`, `admit`, or custom `axiom` declarations. "
    "Prefer minimal targeted Mathlib imports over `import Mathlib`. "
    "Output ONLY a ```lean ... ``` code block."
)
SYS_C_PYTHON = (
    "You are a mathematician writing proofs in MORPH's Python subset.\n"
    "Follow the specification strictly. Output ONLY a ```python ... ``` code block.\n\n"
    + COMPACT_MORPH_SPEC
)
SYS_E_DISCOURSE = "You are a mathematician writing controlled mathematical discourse.\n\n" + COMPACT_DISCOURSE_SPEC


def user_a(t: dict) -> str:
    return f"Prove in Lean 4 ({t['title']}):\n$${t['tex_statement']}$$"


def user_b_assisted(t: dict) -> str:
    return (
        f"Prove in Lean 4 ({t['title']}):\n$${t['tex_statement']}$$\n\n"
        f"Retrieved Mathlib/Lean hint: {t['retrieval_hint']}"
    )


def user_c_python(t: dict) -> str:
    return (
        f"Prove the following theorem in MORPH Python ({t['title']}):\n"
        f"$${t['tex_statement']}$$\n"
        f"Define `def {t['id'].lower()}_thm(...) -> Prop:` matching the exact statement."
    )


def user_e_discourse(t: dict) -> str:
    return (
        f"Prove the following theorem in controlled mathematical discourse ({t['title']}):\n"
        f"$${t['tex_statement']}$$\n"
        "Use the exact line grammar from the spec. Never add extra assumptions."
    )


def main() -> int:
    problems = [
        {
            "id": t.id,
            "family": t.family,
            "held_out": t.held_out,
            "title": t.title,
            "tex_statement": t.tex_statement,
            "retrieval_hint": t.arm_c_retrieval_hint,
        }
        for t in THEOREMS_40
    ]
    for leak in FORBIDDEN_PROMPT_LEAKS:
        for name, spec in (("COMPACT_MORPH_SPEC", COMPACT_MORPH_SPEC), ("COMPACT_DISCOURSE_SPEC", COMPACT_DISCOURSE_SPEC)):
            assert leak not in spec, f"Leak guard triggered: `{leak}` in {name}"

    suite = {
        "schema_version": 1,
        "suite_id": "morph-reference-v1",
        "version": "1.0.0",
        "frozen_utc": "2026-12-08",
        "purpose": (
            "Frozen longitudinal small-model benchmark (policy section 3, Suite A): fixed problems, "
            "fixed prompts, fixed model versions, fixed inference budgets, fixed verification criteria. "
            "Run against successive MORPH versions to measure compiler improvement."
        ),
        "problems": problems,
        "problem_source": {
            "definition": "benchmarks/controlled_experiment.py :: THEOREMS_40",
            "count": len(problems),
            "families": sorted({p["family"] for p in problems}),
            "held_out_ids": [p["id"] for p in problems if p["held_out"]],
            "note": (
                "General mathematical problems (polynomial identities, real/integer/rational "
                "arithmetic, quantifiers, logic, exact certificates). Not MORPH-generated; no "
                "benchmark-specific lowering rules. The 15 held_out flags are historical Round 3 "
                "labels; Suite C requires a FRESH held-out set per evaluation (see "
                "benchmarks/heldout/README.md)."
            ),
        },
        "reference_models": {
            "primary": ["llama3.1:8b", "qwen3.5:9b"],
            "supplementary_small": ["qwen3.5:4b"],
            "policy": "Large models (gemma4:26b, qwen4:35b-a3b-mlx-bf16, ...) may be run as supplementary arms only; they never replace the reference suite.",
        },
        "arms": {
            "A_direct_lean": {
                "description": "Direct Lean 4 generation from the TeX statement (no assistance).",
                "system_prompt": SYS_A,
                "user_prompt_template": "Prove in Lean 4 ({title}):\n$${tex_statement}$$",
                "output_block": "lean",
                "status": "runnable",
            },
            "B_assisted_lean": {
                "description": "Direct Lean 4 with comparable theorem retrieval (per-problem retrieval hint) and Lean diagnostics on repair (policy section 4, arm B).",
                "system_prompt": SYS_B_ASSISTED,
                "user_prompt_template": "Prove in Lean 4 ({title}):\n$${tex_statement}$$\n\nRetrieved Mathlib/Lean hint: {retrieval_hint}",
                "output_block": "lean",
                "retrieval_resource": "per-problem arm_c_retrieval_hint (import + tactic hint); NO hidden reference proofs",
                "status": "runnable",
            },
            "C_morph_python": {
                "description": "MORPH Python frontend (Round 4 PRISM-compact spec) -> certified compilation (lean-mathlib profile).",
                "system_prompt": SYS_C_PYTHON,
                "user_prompt_template": "Prove the following theorem in MORPH Python ({title}):\n$${tex_statement}$$\nDefine `def {id}_thm(...) -> Prop:` matching the exact statement.",
                "output_block": "python",
                "compilation": "MorphCompiler(profile='lean-mathlib').compile_and_verify(proof_frontend='python', statement_frontend='tex', verify=True)",
                "status": "runnable",
            },
            "D_morph_tex": {
                "description": "MORPH TeX proof frontend (policy section 4, arm D).",
                "system_prompt": None,
                "user_prompt_template": None,
                "output_block": "tex",
                "status": "pending_implementation",
                "blocker": "TeX proof frontend not yet implemented (Round 7 milestone M5). TeX is supported as statement frontend only. Arm must not be run or reported until implemented; no placeholder numbers.",
            },
            "E_morph_discourse": {
                "description": "MORPH controlled mathematical discourse frontend (Lambek+DRT, Round 4 compact spec) -> certified compilation.",
                "system_prompt": SYS_E_DISCOURSE,
                "user_prompt_template": "Prove the following theorem in controlled mathematical discourse ({title}):\n$${tex_statement}$$\nUse the exact line grammar from the spec. Never add extra assumptions.",
                "output_block": "discourse",
                "compilation": "MorphCompiler(profile='lean-mathlib').compile_and_verify(proof_frontend='discourse', statement_frontend='tex', verify=True)",
                "status": "runnable",
            },
            "F_combined_frontends": {
                "description": "Combined MORPH frontends (policy section 4, arm F): model may use every supported frontend for the same theorem.",
                "system_prompt": None,
                "user_prompt_template": None,
                "status": "pending_implementation",
                "blocker": "Requires arm D (TeX frontend); definition finalized when D lands. Until then, not run.",
            },
        },
        "controls": {
            "temperature": 0.1,
            "seed": 42,
            "num_predict": 384,
            "max_repairs": 1,
            "think": False,
            "think_fallback": "If the renderer rejects the think knob, retry once without it (Round 6 protocol).",
            "request_timeout_s": 120,
            "compile_timeout_s": 45,
            "theorem_order": "suite problem order (frozen)",
            "hidden_reference_proofs": False,
            "leak_guard": {
                "forbidden_tokens": list(FORBIDDEN_PROMPT_LEAKS),
                "enforcement": "assert every generated prompt (system+user) and every spec text is free of FORBIDDEN_PROMPT_LEAKS before any request",
            },
            "determinism_note": "seed=42 fixes Ollama sampling per (model, prompt); identical prompts across MORPH versions are required for longitudinal comparison.",
        },
        "repair_protocol": {
            "budget": 1,
            "direct_arms_feedback": "Lean 4 rejected your proof ({failure_category}):\n{lean_error}\nReturn ONLY the fixed ```{block} ... ``` block.",
            "morph_arms_feedback": "Your MORPH {frontend} proof did not verify. Fix ONLY the reported issue and return ONLY a ```{block} ... ``` code block:\n\n{format_human_explanation(payload)}",
            "payload_sanitize": "local_repair_requests attached; raw lean_message stripped from diagnostics before feedback (no raw Lean error leakage beyond MORPH's own translated diagnostics for C/E).",
        },
        "extraction": "First ```<block> fenced code block; fallback any fenced block; fallback raw text (controlled_experiment.extract_code).",
        "verification_criteria": {
            "kernel_acceptance": "lake env lean --stdin in the lean-mathlib workspace (Mathlib profile); theorem must elaborate and compile.",
            "axiom_audit": "append `#print axioms <name>`; clean iff axiom report found, no forbidden source tokens (sorry/admit/custom axiom), and axioms subset of {propext, Classical.choice, Quot.sound} (sorryAx and any other axiom forbidden; src/morph/diagnostics.py).",
            "statement_preservation": (
                "MORPH arms: pipeline statement certificate (independent kernel-checked equivalence between the frozen TeX statement and the generated Lean statement); certified_statement requires PROVED + semantically_certified + equivalence_certified. "
                "Direct arms (A/B): the model states its own theorem, so no independent statement certificate is possible; certified_statement is reported False (historical fact: 0/N in Rounds 2-6). Suite v1 keeps the historical prompts for comparability; a fixed-statement variant is a protocol change requiring a new suite version."
            ),
            "first_pass": "verified on repair turn 0",
            "verified": "kernel acceptance + clean axiom audit",
            "certified": "verified + independent statement equivalence certificate (MORPH arms only)",
            "failure_taxonomy": ["syntax_error", "axiom_or_sorry", "statement_mismatch", "missing_obligation", "tactic_or_type_failure", "unknown_identifier_or_tactic", "timeout"],
        },
        "deterministic_suites": {
            "compiler_regression": "python3 -m unittest discover -s tests -p 'test_*.py' (no model inference)",
            "roundtrip_verification": "benchmarks/round6_roundtrip_verification.py (Lean -> discourse -> Lean kernel, zero LLM)",
            "reverse_compilation": "MorphReverseCompiler on kernel-verified sources (Round 6 Arm D/E protocol, zero LLM)",
            "separation_rule": "Deterministic success is NEVER mixed with autonomous model success (policy section 4).",
        },
        "comparability_notes": [
            "Rounds 2-6 used different problem sets, models, and controls (see docs/BENCHMARK_HISTORY.md); their numbers are historical, not longitudinal-suite results.",
            "Suite v1 results are the first directly comparable longitudinal record; each run must record the compiler commit SHA.",
        ],
    }
    OUT.write_text(json.dumps(suite, indent=2) + "\n", encoding="utf-8")
    print(f"frozen suite -> {OUT} ({len(problems)} problems)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
