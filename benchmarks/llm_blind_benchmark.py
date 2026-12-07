"""Local LLM Blind Benchmark Harness: MORPH vs. Direct Lean 4 Generation.

Strictly blind evaluation protocol:
- Model receives ONLY:
  (1) mathematical theorem statement in TeX
  (2) compact Python source-language spec (`docs/MORPH_SOURCE_SPEC.md`) — ZERO Lean syntax,
      ZERO Lean tactic names, ZERO Mathlib declaration names
  (3) translated mathematical diagnostics during bounded repair (<= 2 rounds)
- Baseline arm runs the EXACT same local model on the EXACT same theorem set asking for
  direct Lean 4 source code, evaluated by the exact same Lean 4 compiler + `#print axioms`
  soundness audit (forbidding `sorry`, `admit`, and custom axioms).
- Never invents benchmark results; reports exact measured metrics, tokens, runtime, and
  `astop` hardware telemetry.
"""

from __future__ import annotations

import json
import re
import subprocess
import time
import urllib.error
import urllib.request
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from src.morph.backend.verifier import audit_lean_source_and_output
from src.morph.diagnostics import ProofStatus
from src.morph.pipeline import MorphCompiler
from src.morph.protocol import build_local_repair_requests, format_human_explanation

OLLAMA_URL = "http://127.0.0.1:11434/api/chat"

# Automated leak guard: MORPH blind prompt MUST NEVER contain Lean/Mathlib terminology
FORBIDDEN_PROMPT_LEAKS = (
    "Mathlib",
    "linarith",
    "nlinarith",
    "ring_nf",
    "field_simp",
    "omega",
    "grind",
    ":= by",
    "#print axioms",
    "MorphRuntime",
)


@dataclass(frozen=True)
class BlindProblem:
    id: str
    title: str
    tex_statement: str
    lean_goal_hint: str  # Only for direct-Lean statement verification check, never shown as proof!


BLIND_PROBLEMS: list[BlindProblem] = [
    BlindProblem(
        id="B1",
        title="Difference of squares polynomial identity",
        tex_statement=r"\forall a, b \in \mathbb{R}, (a + b)(a - b) = a^2 - b^2",
        lean_goal_hint="a^2 - b^2",
    ),
    BlindProblem(
        id="B2",
        title="Two-variable AM-GM inequality",
        tex_statement=r"\forall a, b \in \mathbb{R}, 2ab \le a^2 + b^2",
        lean_goal_hint="a^2 + b^2",
    ),
    BlindProblem(
        id="B3",
        title="Four-times product bound (4ab <= (a+b)^2)",
        tex_statement=r"\forall a, b \in \mathbb{R}, 4ab \le (a + b)^2",
        lean_goal_hint="(a + b)^2",
    ),
    BlindProblem(
        id="B4",
        title="Rational division cancellation",
        tex_statement=r"\forall a, b \in \mathbb{Q}, b \neq 0 \implies \frac{a}{b} \cdot b = a",
        lean_goal_hint="(a / b) * b = a",
    ),
    BlindProblem(
        id="B5",
        title="Integer strict successor separation",
        tex_statement=r"\forall n \in \mathbb{Z}, 2n + 1 \neq 2n",
        lean_goal_hint="2 * n + 1",
    ),
    BlindProblem(
        id="B6",
        title="Existential additive inverse over integers",
        tex_statement=r"\forall x \in \mathbb{Z}, \exists y \in \mathbb{Z}, x + y = 0",
        lean_goal_hint="x + y = 0",
    ),
    BlindProblem(
        id="B7",
        title="Propositional conjunction commutativity",
        tex_statement=r"\forall P, Q : \mathrm{Prop}, (P \land Q) \implies (Q \land P)",
        lean_goal_hint="Q ∧ P",
    ),
    BlindProblem(
        id="B8",
        title="Exact Pythagorean triple identity",
        tex_statement=r"5^2 + 12^2 = 13^2",
        lean_goal_hint="13^2",
    ),
]


def query_ollama(
    model: str,
    messages: list[dict[str, str]],
    timeout: int = 120,
) -> tuple[str, int, int, float]:
    """Call local Ollama /api/chat and return (content, prompt_tokens, eval_tokens, elapsed_s)."""
    payload = json.dumps(
        {
            "model": model,
            "messages": messages,
            "stream": False,
            "options": {"temperature": 0.1, "num_predict": 512},
        }
    ).encode("utf-8")
    req = urllib.request.Request(
        OLLAMA_URL,
        data=payload,
        headers={"Content-Type": "application/json"},
        method="POST",
    )
    t0 = time.perf_counter()
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        raw = json.loads(resp.read().decode("utf-8"))
    elapsed = time.perf_counter() - t0
    content = raw.get("message", {}).get("content", "")
    prompt_toks = int(raw.get("prompt_eval_count", 0))
    eval_toks = int(raw.get("eval_count", 0))
    return content, prompt_toks, eval_toks, elapsed


def extract_code_block(text: str, lang: str) -> str:
    m = re.search(rf"```{lang}\s*\n(.*?)```", text, flags=re.DOTALL | re.IGNORECASE)
    if m:
        return m.group(1).strip()
    m2 = re.search(r"```\s*\n(.*?)```", text, flags=re.DOTALL)
    if m2:
        return m2.group(1).strip()
    return text.strip()


def verify_direct_lean(
    lean_code: str,
    workspace_dir: Path,
    timeout: int = 45,
) -> tuple[bool, bool, str]:
    """Verify raw LLM-generated Lean 4 code with the actual Lean compiler + strict axiom/sorry audit."""
    m = re.search(r"(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)", lean_code)
    thm_name = m.group(1) if m else None
    code_to_run = lean_code
    if thm_name:
        code_to_run = f"{lean_code}\n#print axioms {thm_name}\n"

    try:
        proc = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            cwd=str(workspace_dir),
            input=code_to_run,
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return False, False, f"Direct Lean verification timed out after {timeout}s."

    combined = "\n".join(p for p in (proc.stdout, proc.stderr) if p)
    if thm_name is None:
        return False, False, "No theorem declaration found in generated Lean output.\n" + combined[:400]

    audit = audit_lean_source_and_output(code_to_run, thm_name, combined)
    ok = proc.returncode == 0 and audit.clean
    return ok, audit.clean, combined[:600]


def sample_astop() -> str | None:
    try:
        proc = subprocess.run(
            ["/usr/local/bin/astop", "agent-summary"],
            capture_output=True,
            text=True,
            timeout=5,
            check=False,
        )
        if proc.returncode == 0:
            return proc.stdout.strip()
    except Exception:
        pass
    return None


def run_blind_benchmark(
    repo_root: Path,
    model: str = "llama3.1:8b",
    max_repairs: int = 2,
    direct_lean_profile: str = "lean-mathlib",
) -> dict[str, Any]:
    spec_text = (repo_root / "docs" / "MORPH_SOURCE_SPEC.md").read_text(encoding="utf-8")
    for leak in FORBIDDEN_PROMPT_LEAKS:
        assert leak not in spec_text, f"Leak guard triggered: `{leak}` found in MORPH_SOURCE_SPEC.md!"

    morph_compiler = MorphCompiler(repo_root, profile="lean-core")
    direct_compiler = MorphCompiler(repo_root, profile=direct_lean_profile)
    direct_ws = direct_compiler.env_info.workspace_dir

    astop_before = sample_astop()

    morph_rows: list[dict[str, Any]] = []
    direct_rows: list[dict[str, Any]] = []

    morph_system = (
        "You are an ordinary mathematician writing formal proofs in MORPH's Python subset.\n"
        "Follow this specification strictly. Output ONLY a ```python ... ``` code block.\n\n"
        + spec_text
    )

    direct_system = (
        "You are a mathematician asked to write a complete, verified Lean 4 theorem and proof.\n"
        "Do NOT use `sorry` or `admit` or new `axiom` declarations.\n"
        "Output ONLY a ```lean ... ``` code block containing valid Lean 4 code."
    )

    for prob in BLIND_PROBLEMS:
        # ---- Arm 1: MORPH (blind, zero Lean exposure) ----
        messages = [
            {"role": "system", "content": morph_system},
            {
                "role": "user",
                "content": (
                    f"Prove the following theorem in MORPH Python:\n\n"
                    f"Theorem ({prob.title}):\n$${prob.tex_statement}$$\n\n"
                    f"Write a single `def {prob.id.lower()}_thm(...) -> Prop:` function."
                ),
            },
        ]
        total_ptok = 0
        total_etok = 0
        total_time = 0.0
        first_pass_ok = False
        final_ok = False
        stmt_preserved = False
        unresolved_obs = 0
        attempts = 0
        last_status = "OPEN"
        last_trust = "UNVALIDATED"

        for turn in range(max_repairs + 1):
            attempts += 1
            raw_out, pt, et, dt = query_ollama(model, messages)
            total_ptok += pt
            total_etok += et
            total_time += dt
            py_code = extract_code_block(raw_out, "python")

            t_comp = time.perf_counter()
            res = morph_compiler.compile_and_verify(
                proof_source=py_code,
                proof_frontend="python",
                proof_filename=f"{prob.id}_attempt_{turn}.py",
                statement_source=prob.tex_statement,
                statement_frontend="tex",
                statement_filename=f"{prob.id}.tex",
                verify=True,
            )
            total_time += time.perf_counter() - t_comp

            last_status = res.status.value
            last_trust = res.trust_stages.highest_stage()
            stmt_preserved = bool(res.statement_check and res.statement_check.preserved)
            unresolved_obs = len(res.ir.obligations) if res.ir else 0

            if res.status == ProofStatus.PROVED:
                if turn == 0:
                    first_pass_ok = True
                final_ok = True
                break

            # Feed back ONLY translated mathematical diagnostics (zero raw Lean code/errors!)
            diag_payload = res.to_dict()
            diag_payload["local_repair_requests"] = [
                r.to_dict() for r in build_local_repair_requests(res)
            ]
            # Strip raw lean_message to enforce strict zero-Lean visibility
            for d in diag_payload["diagnostics"]:
                d["lean_message"] = None
            math_feedback = format_human_explanation(diag_payload)
            messages.append({"role": "assistant", "content": raw_out})
            messages.append(
                {
                    "role": "user",
                    "content": (
                        "Your MORPH Python proof did not verify. Repair ONLY the failing part based on these mathematical diagnostics "
                        "and return the corrected ```python ... ``` function:\n\n"
                        + math_feedback
                    ),
                }
            )

        morph_rows.append(
            {
                "id": prob.id,
                "title": prob.title,
                "first_pass_verified": first_pass_ok,
                "verified_after_repair": final_ok,
                "statement_preserved": stmt_preserved,
                "status": last_status,
                "highest_trust_stage": last_trust,
                "unresolved_obligations": unresolved_obs,
                "attempts": attempts,
                "runtime_s": round(total_time, 3),
                "prompt_tokens": total_ptok,
                "completion_tokens": total_etok,
            }
        )

        # ---- Arm 2: Direct Lean 4 Baseline (same model, same theorem) ----
        d_messages = [
            {"role": "system", "content": direct_system},
            {
                "role": "user",
                "content": (
                    f"Write a standalone Lean 4 file proving the following theorem (you may import Mathlib or Std):\n\n"
                    f"Theorem ({prob.title}):\n$${prob.tex_statement}$$\n"
                ),
            },
        ]
        d_ptok = 0
        d_etok = 0
        d_time = 0.0
        d_first_ok = False
        d_final_ok = False
        d_clean_axioms = False
        d_attempts = 0
        d_last_err = ""

        for turn in range(max_repairs + 1):
            d_attempts += 1
            raw_out, pt, et, dt = query_ollama(model, d_messages)
            d_ptok += pt
            d_etok += et
            d_time += dt
            lean_code = extract_code_block(raw_out, "lean")

            t_ver = time.perf_counter()
            ok, clean_ax, err_out = verify_direct_lean(lean_code, direct_ws)
            d_time += time.perf_counter() - t_ver
            d_clean_axioms = clean_ax
            d_last_err = err_out

            if ok:
                if turn == 0:
                    d_first_ok = True
                d_final_ok = True
                break

            d_messages.append({"role": "assistant", "content": raw_out})
            d_messages.append(
                {
                    "role": "user",
                    "content": (
                        "The Lean 4 compiler rejected your proof. Fix the errors and return ONLY a ```lean ... ``` block:\n\n"
                        + err_out
                    ),
                }
            )

        direct_rows.append(
            {
                "id": prob.id,
                "title": prob.title,
                "first_pass_verified": d_first_ok,
                "verified_after_repair": d_final_ok,
                "axiom_audit_clean": d_clean_axioms,
                "attempts": d_attempts,
                "runtime_s": round(d_time, 3),
                "prompt_tokens": d_ptok,
                "completion_tokens": d_etok,
                "last_error_excerpt": "" if d_final_ok else d_last_err[:240],
            }
        )

    astop_after = sample_astop()

    report = {
        "model": model,
        "endpoint": OLLAMA_URL,
        "problem_count": len(BLIND_PROBLEMS),
        "max_repair_turns": max_repairs,
        "morph_summary": {
            "first_pass_verified": sum(1 for r in morph_rows if r["first_pass_verified"]),
            "verified_after_repair": sum(1 for r in morph_rows if r["verified_after_repair"]),
            "statement_preserved": sum(1 for r in morph_rows if r["statement_preserved"]),
            "total_unresolved_obligations": sum(r["unresolved_obligations"] for r in morph_rows),
            "total_runtime_s": round(sum(r["runtime_s"] for r in morph_rows), 3),
            "total_prompt_tokens": sum(r["prompt_tokens"] for r in morph_rows),
            "total_completion_tokens": sum(r["completion_tokens"] for r in morph_rows),
        },
        "direct_lean_summary": {
            "profile": direct_lean_profile,
            "first_pass_verified": sum(1 for r in direct_rows if r["first_pass_verified"]),
            "verified_after_repair": sum(1 for r in direct_rows if r["verified_after_repair"]),
            "axiom_audit_clean": sum(1 for r in direct_rows if r["axiom_audit_clean"]),
            "total_runtime_s": round(sum(r["runtime_s"] for r in direct_rows), 3),
            "total_prompt_tokens": sum(r["prompt_tokens"] for r in direct_rows),
            "total_completion_tokens": sum(r["completion_tokens"] for r in direct_rows),
        },
        "morph_results": morph_rows,
        "direct_lean_results": direct_rows,
        "astop_telemetry": {
            "before": astop_before,
            "after": astop_after,
        },
    }
    out_file = repo_root / "benchmarks" / "llm_blind_results.json"
    out_file.write_text(json.dumps(report, indent=2), encoding="utf-8")
    return report


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    rep = run_blind_benchmark(root, model="llama3.1:8b", max_repairs=2)
    print(json.dumps(rep["morph_summary"], indent=2))
    print(json.dumps(rep["direct_lean_summary"], indent=2))
