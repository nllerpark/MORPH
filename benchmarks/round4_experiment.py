"""Round 4 Controlled 7-Arm Local-LLM Experimental Validation on Fresh Held-Out Theorems.

Evaluates 7 arms on 20 completely fresh held-out theorems (never exposed in Round 1-3,
zero reference proofs, identical model/temperature/seed/budget/repair controls):

  Arm A: Direct Lean 4 (raw Lean + Mathlib environment)
  Arm B: Assisted Lean 4 (compact Lean tactic/signature cheat-sheet matched to Arm D spec size)
  Arm C: MORPH Round 3 (Full `MORPH_SOURCE_SPEC.md`, R4 optimizations OFF)
  Arm D: MORPH Round 4 (Compact `COMPACT_MORPH_SPEC`, full R4 pipeline ON: attribute constraints,
         DAG sharing, context-pressure scheduling, De Bruijn cert, certified translation validation)
  Arm E: MORPH Round 4 Discourse + Lambek + DRT (controlled mathematical discourse frontend)
  Arm F: MORPH Round 4 Unoptimized (Compact spec, ablating proof sharing & context scheduling)
  Arm G: MORPH Round 4 Uncertified (DIAGNOSTIC ABLATION ONLY: measures how many statement-mutated
         or uncertified proofs would pass Lean if statement-preservation & certificates were disabled;
         NEVER counted as certified success!)

Models tested (existing local Ollama models only, zero downloads):
  - qwen3.5:9b (`think: false`)
  - llama3.1:8b

Saves complete raw per-theorem and statistical summary JSON to:
  `benchmarks/round4_experiment_results.json`
"""

from __future__ import annotations

import json
import math
import random
import re
import subprocess
import sys
import time
import urllib.request
from dataclasses import dataclass
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from benchmarks.controlled_experiment import (
    extract_code,
    mcnemar_exact_p,
    query_ollama,
    sample_astop,
    verify_lean_snippet,
    wilson_ci_95,
)
from src.morph.backend.verifier import audit_lean_source_and_output
from src.morph.diagnostics import ProofStatus
from src.morph.information.semantic_compression import COMPACT_MORPH_SPEC
from src.morph.pipeline import MorphCompiler
from src.morph.protocol import format_human_explanation


@dataclass(frozen=True)
class HeldOutTheorem:
    id: str
    family: str
    title: str
    tex_statement: str
    assisted_lean_hint: str


# 20 COMPLETELY FRESH HELD-OUT THEOREMS (distinct from Round 3's 40 theorems)
HELDOUT_20: list[HeldOutTheorem] = [
    # Family 1: Polynomial Identities (4)
    HeldOutTheorem("H01", "poly_id", "Cube of difference", r"\forall a, b \in \mathbb{R}, (a - b)^3 = a^3 - 3a^2b + 3ab^2 - b^3", "import Mathlib.Tactic.Ring; use `ring`."),
    HeldOutTheorem("H02", "poly_id", "Difference of cubes", r"\forall a, b \in \mathbb{R}, a^3 - b^3 = (a - b)(a^2 + ab + b^2)", "import Mathlib.Tactic.Ring; use `ring`."),
    HeldOutTheorem("H03", "poly_id", "Difference of fourth powers", r"\forall a, b \in \mathbb{R}, a^4 - b^4 = (a - b)(a + b)(a^2 + b^2)", "import Mathlib.Tactic.Ring; use `ring`."),
    HeldOutTheorem("H04", "poly_id", "Lagrange 2D identity", r"\forall a, b, c, d \in \mathbb{R}, (a^2 + b^2)(c^2 + d^2) = (ac + bd)^2 + (ad - bc)^2", "import Mathlib.Tactic.Ring; use `ring`."),

    # Family 2: Real & Integer Inequalities (4)
    HeldOutTheorem("H05", "ineq", "Nonnegative shifted square", r"\forall x \in \mathbb{R}, 0 \le x^2 + 1", "import Mathlib.Tactic.Positivity; use `positivity` or `nlinarith [sq_nonneg x]`."),
    HeldOutTheorem("H06", "ineq", "Linear-quadratic lower bound", r"\forall x \in \mathbb{R}, 2x - 1 \le x^2", "import Mathlib.Tactic.Linarith; use `nlinarith [sq_nonneg (x - 1)]`."),
    HeldOutTheorem("H07", "ineq", "Sum of three squares nonneg", r"\forall a, b, c \in \mathbb{R}, 0 \le a^2 + b^2 + c^2", "import Mathlib.Tactic.Positivity; use `positivity`."),
    HeldOutTheorem("H08", "ineq", "Two-step integer linear bound", r"\forall a, b, c \in \mathbb{Z}, a \le b \implies b \le c \implies a \le c + 2", "use `omega`."),

    # Family 3: Rational Field Arithmetic (4)
    HeldOutTheorem("H09", "rat_arith", "Left division cancellation", r"\forall a, b \in \mathbb{Q}, b \neq 0 \implies b \cdot \frac{a}{b} = a", "import Mathlib.Tactic.FieldSimp; use `field_simp`."),
    HeldOutTheorem("H10", "rat_arith", "Rational difference over common denominator", r"\forall a, b, c \in \mathbb{Q}, c \neq 0 \implies \frac{a}{c} - \frac{b}{c} = \frac{a - b}{c}", "import Mathlib.Tactic.FieldSimp; use `field_simp`."),
    HeldOutTheorem("H11", "rat_arith", "Rational scaling identity", r"\forall a, b \in \mathbb{Q}, b \neq 0 \implies \frac{3a}{b} \cdot b = 3a", "import Mathlib.Tactic.FieldSimp; use `field_simp`."),
    HeldOutTheorem("H12", "rat_arith", "Rational monotone scaling", r"\forall a, b \in \mathbb{Q}, a \le b \implies 3a - 2 \le 3b - 2", "import Mathlib.Tactic.Linarith; use `linarith`."),

    # Family 4: Quantifiers, Logic & Integer Arithmetic (4)
    HeldOutTheorem("H13", "quant_logic", "Integer difference witness", r"\forall x \in \mathbb{Z}, \exists y \in \mathbb{Z}, x - y = 1", "provide witness `⟨x - 1, by omega⟩`."),
    HeldOutTheorem("H14", "quant_logic", "Triple existence witness", r"\forall n \in \mathbb{N}, \exists m \in \mathbb{N}, m = 3n", "provide witness `⟨3 * n, rfl⟩`."),
    HeldOutTheorem("H15", "quant_logic", "Disjunction commutativity", r"\forall P, Q : \mathrm{Prop}, (P \lor Q) \implies (Q \lor P)", "use `intro h; exact h.symm` or `tauto`."),
    HeldOutTheorem("H16", "quant_logic", "Modus ponens curry", r"\forall P, Q : \mathrm{Prop}, P \implies (P \implies Q) \implies Q", "use `intro hp hpq; exact hpq hp`."),

    # Family 5: Integer Order, Case/Parity & Exact Certificates (4)
    HeldOutTheorem("H17", "arith_cert", "Strict integer double gap", r"\forall n \in \mathbb{Z}, 2n < 2n + 3", "use `omega`."),
    HeldOutTheorem("H18", "arith_cert", "Natural linear shift", r"\forall a, b \in \mathbb{N}, a \le b \implies 2a + 1 \le 2b + 4", "use `omega`."),
    HeldOutTheorem("H19", "arith_cert", "Pythagorean triple 7-24-25", r"7^2 + 24^2 = 25^2", "use `decide` or `norm_num`."),
    HeldOutTheorem("H20", "arith_cert", "Concrete cube inequality", r"4^3 < 65", "use `decide` or `norm_num`."),
]


COMPACT_ASSISTED_LEAN_SPEC = """Lean 4 + Mathlib Proof Spec (compact):
Output ONLY one ```lean ... ``` block. Never use `sorry` or `admit`.
Imports: `import Mathlib.Tactic` (provides `ring`, `linarith`, `nlinarith`, `positivity`, `field_simp`, `omega`, `norm_num`, `tauto`, `decide`).
Types: `ℕ`, `ℤ`, `ℚ`, `ℝ`, `Prop`.
Examples:
- `theorem t (a b : ℝ) : (a + b)^2 = a^2 + 2*a*b + b^2 := by ring`
- `theorem t (a b : ℚ) (hb : b ≠ 0) : a / b * b = a := by field_simp`
- `theorem t (x : ℤ) : ∃ y : ℤ, x + y = 0 := ⟨-x, by omega⟩`
- `theorem t (P Q : Prop) : P ∧ Q → Q ∧ P := by tauto`
Match the exact mathematical statement cleanly."""


COMPACT_DISCOURSE_SPEC = """MORPH Controlled Mathematical Discourse Spec (compact):
Output ONLY one ```discourse ... ``` block. No Lean syntax, no sorry.
Exact line grammar:
Theorem <name>:
Let <vars> in <Type>.         # Types: Nat, Int, Rat, Real, Prop (omit if no variables)
Assume h1: <prop>.            # ONLY hypotheses stated in the theorem
Goal: <prop>.                 # Use ^ for power, = for equality, <=, >=, !=, and, or, implies(P,Q), exists(y,T,P)
Therefore <prop>.             # Or: Since h1, s1: <prop>.  /  Certify c1: <prop>.
QED.
Rules: Match binders, assumptions, and Goal EXACTLY. Never add extra assumptions."""


def _run_lean_arm(
    model: str,
    thm: HeldOutTheorem,
    workspace_dir: Path,
    assisted: bool,
    max_repairs: int = 1,
) -> dict[str, Any]:
    if assisted:
        sys_prompt = COMPACT_ASSISTED_LEAN_SPEC
        user_prompt = (
            f"Prove theorem `{thm.id}` in Lean 4:\n"
            f"Statement (TeX): {thm.tex_statement}\n"
            f"Hint: {thm.assisted_lean_hint}\n"
            "Output ONLY ```lean ... ```."
        )
    else:
        sys_prompt = "You are a Lean 4 theorem prover. Output ONLY a single ```lean ... ``` code block with a complete proof (no `sorry` or `admit`)."
        user_prompt = (
            f"Prove theorem `{thm.id}` in Lean 4 (Mathlib is available):\n"
            f"Statement (TeX): {thm.tex_statement}\n"
            "Output ONLY ```lean ... ```."
        )

    messages = [{"role": "system", "content": sys_prompt}, {"role": "user", "content": user_prompt}]
    in_tok = out_tok = 0
    inf_s = comp_s = 0.0
    first_pass = False
    verified = False
    clean_axioms = False
    fail_cat = "unknown"
    repairs = 0

    for attempt in range(max_repairs + 1):
        try:
            reply, pt, ct, dt = query_ollama(model, messages, num_predict=320, timeout=75)
        except Exception as exc:
            fail_cat = f"llm_error:{type(exc).__name__}"
            break
        in_tok += pt
        out_tok += ct
        inf_s += dt
        code = extract_code(reply, "lean")
        ok, clean, fcat, err_txt, cs = verify_lean_snippet(code, workspace_dir, timeout=35)
        comp_s += cs
        verified = ok
        clean_axioms = clean
        fail_cat = fcat
        if attempt == 0 and ok:
            first_pass = True
        if ok:
            break
        if attempt < max_repairs:
            repairs += 1
            messages.append({"role": "assistant", "content": reply})
            messages.append(
                {
                    "role": "user",
                    "content": f"Lean compiler error:\n{err_txt[:350]}\nFix and output ONLY ```lean ... ```.",
                }
            )

    return {
        "id": thm.id,
        "family": thm.family,
        "first_pass": first_pass,
        "verified": verified,
        "certified_stmt": False,  # Raw Lean has no independent source-to-target certificate
        "clean_axioms": clean_axioms,
        "repairs": repairs,
        "failure_cat": fail_cat,
        "input_tokens": in_tok,
        "output_tokens": out_tok,
        "inference_s": round(inf_s, 3),
        "compile_s": round(comp_s, 3),
    }


def _run_morph_arm(
    model: str,
    thm: HeldOutTheorem,
    compiler: MorphCompiler,
    spec_text: str,
    frontend: str,
    check_statement: bool = True,
    max_repairs: int = 1,
) -> dict[str, Any]:
    lang_tag = "python" if frontend == "python" else "discourse"
    messages = [
        {"role": "system", "content": spec_text},
        {
            "role": "user",
            "content": (
                f"Prove theorem `{thm.id}` using the MORPH {frontend} format.\n"
                f"Statement (TeX): {thm.tex_statement}\n"
                f"Output ONLY a single ```{lang_tag} ... ``` block."
            ),
        },
    ]

    in_tok = out_tok = 0
    inf_s = comp_s = 0.0
    first_pass = False
    verified = False
    certified_stmt = False
    uncertified_slip = False
    clean_axioms = False
    fail_cat = "unknown"
    repairs = 0
    peak_live = 0
    dup_removed = 0
    math_cost = 0
    admin_cost = 0

    for attempt in range(max_repairs + 1):
        try:
            reply, pt, ct, dt = query_ollama(model, messages, num_predict=320, timeout=75)
        except Exception as exc:
            fail_cat = f"llm_error:{type(exc).__name__}"
            break
        in_tok += pt
        out_tok += ct
        inf_s += dt
        src = extract_code(reply, lang_tag)

        t0 = time.perf_counter()
        res = compiler.compile_and_verify(
            proof_source=src,
            proof_frontend=frontend,
            statement_source=thm.tex_statement if check_statement else None,
            statement_frontend="tex",
            verify=True,
            max_local_repairs=2,
        )
        comp_s += time.perf_counter() - t0

        if res.complexity_profile is not None:
            peak_live = res.complexity_profile.peak_live_context
            math_cost = res.complexity_profile.math_cost
            admin_cost = res.complexity_profile.target_lean_admin_cost
        if res.dag_compression is not None:
            dup_removed = res.dag_compression.duplicates_removed

        clean_axioms = bool(res.axiom_audit and res.axiom_audit.clean)
        if check_statement:
            ok = res.status == ProofStatus.PROVED and res.trust_stages.semantically_certified
            certified_stmt = bool(res.statement_check and res.statement_check.preserved and res.trust_stages.semantically_certified)
        else:
            # Arm G diagnostic: check whether proof passed Lean kernel WITHOUT statement check,
            # AND separately verify whether it actually matched the target statement!
            ok = res.trust_stages.kernel_verified
            if ok:
                # Re-check statement preservation post-hoc to detect silent statement drift!
                chk = compiler.compile_and_verify(
                    proof_source=src,
                    proof_frontend=frontend,
                    statement_source=thm.tex_statement,
                    statement_frontend="tex",
                    verify=False,
                )
                matched = bool(chk.statement_check and chk.statement_check.preserved)
                if not matched:
                    uncertified_slip = True
                certified_stmt = False  # Arm G is explicitly uncertified!

        verified = ok
        if ok:
            fail_cat = "none"
            if attempt == 0:
                first_pass = True
            break

        fail_cat = res.diagnostics[0].code if res.diagnostics else "verification_failed"
        if attempt < max_repairs:
            repairs += 1
            feedback = format_human_explanation(res.to_dict())
            messages.append({"role": "assistant", "content": reply})
            messages.append(
                {
                    "role": "user",
                    "content": f"Compiler diagnostic:\n{feedback[:450]}\nFix the proof and output ONLY ```{lang_tag} ... ```.",
                }
            )

    return {
        "id": thm.id,
        "family": thm.family,
        "first_pass": first_pass,
        "verified": verified,
        "certified_stmt": certified_stmt,
        "uncertified_slip": uncertified_slip,
        "clean_axioms": clean_axioms,
        "repairs": repairs,
        "failure_cat": fail_cat,
        "input_tokens": in_tok,
        "output_tokens": out_tok,
        "inference_s": round(inf_s, 3),
        "compile_s": round(comp_s, 3),
        "peak_live_context": peak_live,
        "duplicates_removed": dup_removed,
        "math_cost": math_cost,
        "target_admin_cost": admin_cost,
    }


def _summarize_arm(rows: list[dict[str, Any]]) -> dict[str, Any]:
    n = len(rows)
    v = sum(1 for r in rows if r["verified"])
    fp = sum(1 for r in rows if r["first_pass"])
    cert = sum(1 for r in rows if r.get("certified_stmt"))
    slips = sum(1 for r in rows if r.get("uncertified_slip"))
    in_tok = sum(r["input_tokens"] for r in rows)
    out_tok = sum(r["output_tokens"] for r in rows)
    inf_s = round(sum(r["inference_s"] for r in rows), 2)
    comp_s = round(sum(r["compile_s"] for r in rows), 2)
    rep = sum(r["repairs"] for r in rows)
    return {
        "n": n,
        "first_pass": fp,
        "verified": v,
        "verified_rate": round(v / n, 4) if n else 0.0,
        "wilson_95_ci": list(wilson_ci_95(v, n)),
        "certified_stmt": cert,
        "uncertified_slips": slips,
        "input_tokens": in_tok,
        "output_tokens": out_tok,
        "total_tokens": in_tok + out_tok,
        "mean_input_tokens": round(in_tok / n, 1) if n else 0.0,
        "inference_s": inf_s,
        "compile_s": comp_s,
        "total_repairs": rep,
    }


def run_experiment() -> dict[str, Any]:
    t_all = time.perf_counter()
    astop_before = sample_astop()

    full_spec = (REPO_ROOT / "docs" / "MORPH_SOURCE_SPEC.md").read_text(encoding="utf-8")

    # Compilers using prebuilt Mathlib profile (so Real/Rat/Ring/Linarith all work cleanly)
    c_r3 = MorphCompiler(
        REPO_ROOT,
        profile="lean-mathlib",
        enable_proof_sharing=False,
        enable_context_scheduling=False,
        enable_attribute_constraints=False,
    )
    c_r4 = MorphCompiler(REPO_ROOT, profile="lean-mathlib")
    c_r4_unopt = MorphCompiler(
        REPO_ROOT,
        profile="lean-mathlib",
        enable_proof_sharing=False,
        enable_context_scheduling=False,
    )
    mathlib_ws = c_r4.env_info.workspace_dir

    # Deterministic randomized theorem order
    rng = random.Random(20260404)
    ordered = list(HELDOUT_20)
    rng.shuffle(ordered)

    models = ["qwen3.5:9b", "llama3.1:8b"]
    results_by_model: dict[str, Any] = {}

    for model in models:
        print(f"\n=== Running 7-Arm Round 4 Experiment on {model} ({len(ordered)} fresh held-out theorems) ===", flush=True)
        arms: dict[str, list[dict[str, Any]]] = {k: [] for k in ("A_direct_lean", "B_assisted_lean", "C_morph_r3_fullspec", "D_morph_r4_compact", "E_morph_r4_discourse", "F_morph_r4_unopt", "G_morph_r4_uncertified")}

        for idx, thm in enumerate(ordered, start=1):
            print(f"  [{model}] {idx:02d}/{len(ordered)} {thm.id} ({thm.family})...", flush=True)
            arms["A_direct_lean"].append(_run_lean_arm(model, thm, mathlib_ws, assisted=False, max_repairs=1))
            arms["B_assisted_lean"].append(_run_lean_arm(model, thm, mathlib_ws, assisted=True, max_repairs=1))
            arms["C_morph_r3_fullspec"].append(_run_morph_arm(model, thm, c_r3, full_spec, "python", check_statement=True, max_repairs=1))
            arms["D_morph_r4_compact"].append(_run_morph_arm(model, thm, c_r4, COMPACT_MORPH_SPEC, "python", check_statement=True, max_repairs=1))
            arms["E_morph_r4_discourse"].append(_run_morph_arm(model, thm, c_r4, COMPACT_DISCOURSE_SPEC, "discourse", check_statement=True, max_repairs=1))
            arms["F_morph_r4_unopt"].append(_run_morph_arm(model, thm, c_r4_unopt, COMPACT_MORPH_SPEC, "python", check_statement=True, max_repairs=1))
            arms["G_morph_r4_uncertified"].append(_run_morph_arm(model, thm, c_r4, COMPACT_MORPH_SPEC, "python", check_statement=False, max_repairs=1))

        summaries = {k: _summarize_arm(v) for k, v in arms.items()}

        # Paired McNemar tests vs Arm D (MORPH Round 4 Compact Certified)
        def paired_p(arm1: str, arm2: str) -> dict[str, Any]:
            r1 = {r["id"]: r["verified"] for r in arms[arm1]}
            r2 = {r["id"]: r["verified"] for r in arms[arm2]}
            w1 = sum(1 for tid in r1 if r1[tid] and not r2[tid])
            w2 = sum(1 for tid in r1 if r2[tid] and not r1[tid])
            return {"arm1_only": w1, "arm2_only": w2, "mcnemar_exact_p": mcnemar_exact_p(w1, w2)}

        stats = {
            "D_vs_A_direct_lean": paired_p("D_morph_r4_compact", "A_direct_lean"),
            "D_vs_B_assisted_lean": paired_p("D_morph_r4_compact", "B_assisted_lean"),
            "D_vs_C_morph_r3": paired_p("D_morph_r4_compact", "C_morph_r3_fullspec"),
            "E_discourse_vs_A_direct_lean": paired_p("E_morph_r4_discourse", "A_direct_lean"),
            "input_token_reduction_D_vs_C_pct": round(
                100.0 * (1.0 - summaries["D_morph_r4_compact"]["input_tokens"] / max(1, summaries["C_morph_r3_fullspec"]["input_tokens"])),
                2,
            ),
        }
        astop_mid = sample_astop()
        results_by_model[model] = {
            "summaries": summaries,
            "paired_stats": stats,
            "astop_snapshot": astop_mid,
            "arms": arms,
        }
        print(f"  Summary ({model}):", flush=True)
        for ak, sm in summaries.items():
            print(
                f"    {ak:24s}: {sm['verified']:2d}/{sm['n']} (1st={sm['first_pass']:2d}, cert={sm['certified_stmt']:2d}, slips={sm['uncertified_slips']}, in_tok={sm['input_tokens']}, out_tok={sm['output_tokens']})",
                flush=True,
            )
        print(f"  Input token reduction D vs C: {stats['input_token_reduction_D_vs_C_pct']}%", flush=True)

    astop_after = sample_astop()
    output = {
        "experiment": "MORPH Round 4 Controlled 7-Arm Held-Out Experiment",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "wall_time_s": round(time.perf_counter() - t_all, 2),
        "num_theorems": len(ordered),
        "theorem_order": [t.id for t in ordered],
        "astop_before": astop_before,
        "astop_after": astop_after,
        "models": results_by_model,
    }
    out_path = REPO_ROOT / "benchmarks" / "round4_experiment_results.json"
    out_path.write_text(json.dumps(output, indent=2), encoding="utf-8")
    print(f"\nSaved complete 7-arm results -> {out_path}", flush=True)
    return output


if __name__ == "__main__":
    run_experiment()
