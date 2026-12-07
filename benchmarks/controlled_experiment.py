"""MORPH Round 3 Controlled 40-Theorem Multi-Model 3-Arm Blind Experiment (Section 8).

Compares under identical controls (theorem order, temperature, seed, completion budget,
repair count, and wall-clock timeout):
  Arm A: Direct Lean 4 generation (full Mathlib environment available; raw Lean errors)
  Arm B: MORPH blind compilation (ZERO Lean syntax, tactic names, or Mathlib names in prompts;
         certified translation validation + independent P <-> Q statement certificate;
         translated mathematical diagnostics only)
  Arm C: Direct Lean 4 with equivalent theorem-retrieval & translated diagnostic assistance
         (full Mathlib environment + curated domain lemma/tactic retrieval hints)

Measures:
  first-pass success, final kernel-verified success, independently certified statement
  preservation, input/output/total tokens, wall-clock / inference / compilation times,
  failure categories, Wilson 95% CIs, paired McNemar exact p-values, and `astop` telemetry.
"""

from __future__ import annotations

import json
import math
import random
import re
import subprocess
import time
import urllib.request
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from src.morph.backend.verifier import audit_lean_source_and_output
from src.morph.diagnostics import ProofStatus
from src.morph.pipeline import MorphCompiler
from src.morph.protocol import build_local_repair_requests, format_human_explanation

OLLAMA_URL = "http://127.0.0.1:11434/api/chat"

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
class ExpTheorem:
    id: str
    family: str
    held_out: bool
    title: str
    tex_statement: str
    arm_c_retrieval_hint: str  # Equivalent theorem/tactic retrieval hint for Arm C ONLY!


THEOREMS_40: list[ExpTheorem] = [
    # --- Family 1: Polynomial Identities (6) ---
    ExpTheorem("T01", "poly_id", False, "Square of sum", r"\forall a, b \in \mathbb{R}, (a + b)^2 = a^2 + 2ab + b^2", "import Mathlib.Tactic.Ring; tactic `ring` closes polynomial identities over ℝ."),
    ExpTheorem("T02", "poly_id", False, "Square of difference", r"\forall a, b \in \mathbb{R}, (a - b)^2 = a^2 - 2ab + b^2", "import Mathlib.Tactic.Ring; tactic `ring` closes polynomial identities over ℝ."),
    ExpTheorem("T03", "poly_id", False, "Difference of squares", r"\forall a, b \in \mathbb{R}, (a + b)(a - b) = a^2 - b^2", "import Mathlib.Tactic.Ring; tactic `ring` closes polynomial identities over ℝ."),
    ExpTheorem("T04", "poly_id", False, "Sum of squares identity", r"\forall a, b \in \mathbb{R}, (a + b)^2 + (a - b)^2 = 2a^2 + 2b^2", "import Mathlib.Tactic.Ring; tactic `ring` closes polynomial identities over ℝ."),
    ExpTheorem("T05", "poly_id", True, "Difference of squares of sums", r"\forall a, b \in \mathbb{R}, (a + b)^2 - (a - b)^2 = 4ab", "import Mathlib.Tactic.Ring; tactic `ring` closes polynomial identities over ℝ."),
    ExpTheorem("T06", "poly_id", True, "Binomial cube expansion", r"\forall a, b \in \mathbb{R}, (a + b)^3 = a^3 + 3a^2b + 3ab^2 + b^3", "import Mathlib.Tactic.Ring; tactic `ring` closes polynomial identities over ℝ."),

    # --- Family 2: Real Quadratic & Algebraic Inequalities (7) ---
    ExpTheorem("T07", "real_ineq", False, "Nonnegativity of square", r"\forall x \in \mathbb{R}, 0 \le x^2", "import Mathlib.Tactic.Positivity; `sq_nonneg x` or `positivity`."),
    ExpTheorem("T08", "real_ineq", False, "Two-variable AM-GM", r"\forall a, b \in \mathbb{R}, 2ab \le a^2 + b^2", "import Mathlib.Tactic.Linarith; `nlinarith [sq_nonneg (a - b)]`."),
    ExpTheorem("T09", "real_ineq", False, "Four-times product bound", r"\forall a, b \in \mathbb{R}, 4ab \le (a + b)^2", "import Mathlib.Tactic.Linarith; `nlinarith [sq_nonneg (a - b)]`."),
    ExpTheorem("T10", "real_ineq", False, "Sum of squares nonneg", r"\forall a, b \in \mathbb{R}, 0 \le a^2 + b^2", "import Mathlib.Tactic.Positivity; `positivity` or `nlinarith [sq_nonneg a, sq_nonneg b]`."),
    ExpTheorem("T11", "real_ineq", True, "Cauchy-like sum bound", r"\forall a, b \in \mathbb{R}, (a + b)^2 \le 2a^2 + 2b^2", "import Mathlib.Tactic.Linarith; `nlinarith [sq_nonneg (a - b)]`."),
    ExpTheorem("T12", "real_ineq", True, "Three-variable cyclic inequality", r"\forall a, b, c \in \mathbb{R}, ab + bc + ca \le a^2 + b^2 + c^2", "import Mathlib.Tactic.Linarith; `nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]`."),
    ExpTheorem("T13", "real_ineq", True, "Real linear transitivity", r"\forall a, b, c \in \mathbb{R}, a \le b \implies b \le c \implies a \le c", "import Mathlib.Tactic.Linarith; `linarith` or `le_trans`."),

    # --- Family 3: Rational Field Arithmetic (5) ---
    ExpTheorem("T14", "rat_arith", False, "Right division cancellation", r"\forall a, b \in \mathbb{Q}, b \neq 0 \implies \frac{a}{b} \cdot b = a", "import Mathlib.Tactic.FieldSimp; `field_simp` or `div_mul_cancel₀`."),
    ExpTheorem("T15", "rat_arith", False, "Self division equals one", r"\forall a \in \mathbb{Q}, a \neq 0 \implies \frac{a}{a} = 1", "import Mathlib.Tactic.FieldSimp; `field_simp` or `div_self`."),
    ExpTheorem("T16", "rat_arith", False, "Rational sum over common denominator", r"\forall a, b, c \in \mathbb{Q}, c \neq 0 \implies \frac{a}{c} + \frac{b}{c} = \frac{a + b}{c}", "import Mathlib.Tactic.FieldSimp; `field_simp` or `add_div`."),
    ExpTheorem("T17", "rat_arith", True, "Rational scaling cancellation", r"\forall a, b \in \mathbb{Q}, b \neq 0 \implies \frac{2a}{b} \cdot b = 2a", "import Mathlib.Tactic.FieldSimp; `field_simp`."),
    ExpTheorem("T18", "rat_arith", True, "Rational linear inequality", r"\forall a, b \in \mathbb{Q}, a \le b \implies 2a + 1 \le 2b + 1", "import Mathlib.Tactic.Linarith; `linarith`."),

    # --- Family 4: Integer & Natural Linear Arithmetic (6) ---
    ExpTheorem("T19", "int_arith", False, "Odd vs even separation", r"\forall n \in \mathbb{Z}, 2n + 1 \neq 2n", "tactic `omega` closes linear integer arithmetic."),
    ExpTheorem("T20", "int_arith", False, "Integer successor strict inequality", r"\forall n \in \mathbb{Z}, n < n + 1", "tactic `omega` closes linear integer arithmetic."),
    ExpTheorem("T21", "int_arith", False, "Integer monotonicity under addition", r"\forall a, b, c \in \mathbb{Z}, a \le b \implies a + c \le b + c", "tactic `omega` closes linear integer arithmetic."),
    ExpTheorem("T22", "int_arith", False, "Double negation identity", r"\forall x \in \mathbb{Z}, -(-x) = x", "tactic `omega` or `Int.neg_neg`."),
    ExpTheorem("T23", "int_arith", True, "Natural number monotonicity", r"\forall a, b \in \mathbb{N}, a \le b \implies 3a + 2 \le 3b + 5", "tactic `omega` closes linear natural-number arithmetic."),
    ExpTheorem("T24", "int_arith", True, "Integer midpoint inequality", r"\forall a, b \in \mathbb{Z}, a \le b \implies 2a \le a + b", "tactic `omega` closes linear integer arithmetic."),

    # --- Family 5: Quantified Propositions (5) ---
    ExpTheorem("T25", "quantifiers", False, "Additive inverse existence", r"\forall x \in \mathbb{Z}, \exists y \in \mathbb{Z}, x + y = 0", "provide witness `⟨-x, by omega⟩`."),
    ExpTheorem("T26", "quantifiers", False, "Successor witness existence", r"\forall x \in \mathbb{Z}, \exists y \in \mathbb{Z}, y = x + 1", "provide witness `⟨x + 1, rfl⟩`."),
    ExpTheorem("T27", "quantifiers", False, "Even double existence", r"\forall n \in \mathbb{N}, \exists m \in \mathbb{N}, m = 2n", "provide witness `⟨2 * n, rfl⟩`."),
    ExpTheorem("T28", "quantifiers", True, "Shifted sum existence", r"\forall x \in \mathbb{Z}, \exists y \in \mathbb{Z}, x + y = 5", "provide witness `⟨5 - x, by omega⟩`."),
    ExpTheorem("T29", "quantifiers", True, "Real additive inverse existence", r"\forall x \in \mathbb{R}, \exists y \in \mathbb{R}, x + y = 0", "provide witness `⟨-x, by ring⟩`."),

    # --- Family 6: Propositional Logic & Implications (5) ---
    ExpTheorem("T30", "logic", False, "Conjunction commutativity", r"\forall P, Q : \mathrm{Prop}, (P \land Q) \implies (Q \land P)", "use `intro ⟨hp, hq⟩; exact ⟨hq, hp⟩` or `tauto`."),
    ExpTheorem("T31", "logic", False, "Conjunction left projection", r"\forall P, Q : \mathrm{Prop}, (P \land Q) \implies P", "use `intro h; exact h.1` or `tauto`."),
    ExpTheorem("T32", "logic", False, "Disjunction left introduction", r"\forall P, Q : \mathrm{Prop}, P \implies (P \lor Q)", "use `intro h; exact Or.inl h` or `tauto`."),
    ExpTheorem("T33", "logic", True, "Implication transitivity", r"\forall P, Q, R : \mathrm{Prop}, (P \implies Q) \implies (Q \implies R) \implies (P \implies R)", "use `intro h1 h2 hp; exact h2 (h1 hp)` or `tauto`."),
    ExpTheorem("T34", "logic", True, "Conjunction associativity", r"\forall P, Q, R : \mathrm{Prop}, ((P \land Q) \land R) \implies (P \land (Q \land R))", "use `tauto` or destructuring `⟨⟨hp, hq⟩, hr⟩`."),

    # --- Family 7: Exact Computational Certificates (6) ---
    ExpTheorem("T35", "exact_cert", False, "Pythagorean triple 3-4-5", r"3^2 + 4^2 = 5^2", "tactic `decide` or `norm_num`."),
    ExpTheorem("T36", "exact_cert", False, "Pythagorean triple 5-12-13", r"5^2 + 12^2 = 13^2", "tactic `decide` or `norm_num`."),
    ExpTheorem("T37", "exact_cert", False, "Pythagorean triple 8-15-17", r"8^2 + 15^2 = 17^2", "tactic `decide` or `norm_num`."),
    ExpTheorem("T38", "exact_cert", False, "Pythagorean triple 17-144-145", r"17^2 + 144^2 = 145^2", "tactic `decide` or `norm_num`."),
    ExpTheorem("T39", "exact_cert", True, "Cube sum identity 3^3+4^3+5^3=6^3", r"3^3 + 4^3 + 5^3 = 6^3", "tactic `decide` or `norm_num`."),
    ExpTheorem("T40", "exact_cert", True, "Concrete strict power inequality", r"2^{10} < 1025", "tactic `decide` or `norm_num`."),
]


def wilson_ci_95(k: int, n: int) -> tuple[float, float]:
    """95% Wilson score confidence interval for binomial proportion k/n."""
    if n == 0:
        return (0.0, 0.0)
    z = 1.959963984540054
    p = k / n
    denom = 1.0 + z * z / n
    center = (p + z * z / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + z * z / (4.0 * n)) / n)) / denom
    return (round(max(0.0, center - half), 4), round(min(1.0, center + half), 4))


def mcnemar_exact_p(b_wins: int, other_wins: int) -> float:
    """Two-sided exact McNemar test p-value from discordant pair counts."""
    n = b_wins + other_wins
    if n == 0:
        return 1.0
    k = min(b_wins, other_wins)
    tail = sum(math.comb(n, i) for i in range(k + 1)) / (2.0 ** n)
    return round(min(1.0, 2.0 * tail), 6)


def query_ollama(
    model: str,
    messages: list[dict[str, str]],
    num_predict: int = 384,
    timeout: int = 90,
) -> tuple[str, int, int, float]:
    body: dict[str, Any] = {
        "model": model,
        "messages": messages,
        "stream": False,
        "options": {"temperature": 0.1, "seed": 42, "num_predict": num_predict},
    }
    if "qwen3.5" in model or "qwen3.6" in model:
        body["think"] = False
    req = urllib.request.Request(
        OLLAMA_URL,
        data=json.dumps(body).encode("utf-8"),
        headers={"Content-Type": "application/json"},
        method="POST",
    )
    t0 = time.perf_counter()
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        raw = json.loads(resp.read().decode("utf-8"))
    dt = time.perf_counter() - t0
    content = raw.get("message", {}).get("content", "")
    return content, int(raw.get("prompt_eval_count", 0)), int(raw.get("eval_count", 0)), dt


def extract_code(text: str, lang: str) -> str:
    m = re.search(rf"```{lang}\s*\n(.*?)```", text, flags=re.DOTALL | re.IGNORECASE)
    if m:
        return m.group(1).strip()
    m2 = re.search(r"```\s*\n(.*?)```", text, flags=re.DOTALL)
    if m2:
        return m2.group(1).strip()
    return text.strip()


def verify_lean_snippet(lean_code: str, workspace_dir: Path, timeout: int = 30) -> tuple[bool, bool, str, str, float]:
    """Return `(verified, clean_axioms, failure_cat, error_text, compile_time_s)`."""
    t0 = time.perf_counter()
    m = re.search(r"(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)", lean_code)
    thm_name = m.group(1) if m else None
    code = f"{lean_code}\n#print axioms {thm_name}\n" if thm_name else lean_code

    try:
        proc = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            cwd=str(workspace_dir),
            input=code,
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return False, False, "timeout", f"Lean timed out after {timeout}s", time.perf_counter() - t0

    compile_s = time.perf_counter() - t0
    combined = "\n".join(p for p in (proc.stdout, proc.stderr) if p)
    if thm_name is None:
        return False, False, "syntax_error", "No theorem declaration found.", compile_s

    audit = audit_lean_source_and_output(code, thm_name, combined)
    if proc.returncode == 0 and audit.clean:
        return True, True, "none", "", compile_s

    if audit.forbidden_tokens or audit.forbidden_axioms:
        cat = "axiom_or_sorry"
    elif "unexpected token" in combined or "expected" in combined:
        cat = "syntax_error"
    elif "Unknown identifier" in combined or "Unknown constant" in combined or "unknown tactic" in combined:
        cat = "unknown_identifier_or_tactic"
    else:
        cat = "tactic_or_type_failure"
    return False, audit.clean, cat, combined[:500], compile_s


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


def run_model_experiment(
    repo_root: Path,
    model: str,
    theorems: list[ExpTheorem],
    max_repairs: int = 1,
) -> dict[str, Any]:
    spec_text = (repo_root / "docs" / "MORPH_SOURCE_SPEC.md").read_text(encoding="utf-8")
    for leak in FORBIDDEN_PROMPT_LEAKS:
        assert leak not in spec_text, f"Leak guard triggered: `{leak}` in MORPH_SOURCE_SPEC.md"

    morph_compiler = MorphCompiler(repo_root, profile="lean-core")
    ml_compiler = MorphCompiler(repo_root, profile="lean-mathlib")
    lean_ws = ml_compiler.env_info.workspace_dir

    sys_arm_a = (
        "Write a complete, verified Lean 4 theorem and proof. "
        "Do NOT use `sorry`, `admit`, or custom `axiom` declarations. "
        "Output ONLY a ```lean ... ``` code block."
    )
    sys_arm_b = (
        "You are a mathematician writing proofs in MORPH's Python subset.\n"
        "Follow the specification strictly. Output ONLY a ```python ... ``` code block.\n\n"
        + spec_text
    )
    sys_arm_c = (
        "Write a complete, verified Lean 4 theorem and proof using the provided Mathlib/Lean "
        "retrieval hints. Do NOT use `sorry`, `admit`, or custom `axiom` declarations. "
        "Prefer minimal targeted Mathlib imports over `import Mathlib`. "
        "Output ONLY a ```lean ... ``` code block."
    )

    arm_rows: dict[str, list[dict[str, Any]]] = {"A_direct_lean": [], "B_morph": [], "C_assisted_lean": []}

    for thm in theorems:
        # ---------------- Arm A: Direct Lean ----------------
        msgs_a = [
            {"role": "system", "content": sys_arm_a},
            {"role": "user", "content": f"Prove in Lean 4 ({thm.title}):\n$${thm.tex_statement}$$"},
        ]
        a_res = _run_lean_arm(model, msgs_a, lean_ws, max_repairs, assisted_hint=None)
        a_res["id"] = thm.id
        a_res["family"] = thm.family
        a_res["held_out"] = thm.held_out
        arm_rows["A_direct_lean"].append(a_res)

        # ---------------- Arm B: MORPH Blind ----------------
        msgs_b = [
            {"role": "system", "content": sys_arm_b},
            {
                "role": "user",
                "content": (
                    f"Prove the following theorem in MORPH Python ({thm.title}):\n"
                    f"$${thm.tex_statement}$$\n"
                    f"Define `def {thm.id.lower()}_thm(...) -> Prop:` matching the exact statement."
                ),
            },
        ]
        b_res = _run_morph_arm(model, msgs_b, thm, morph_compiler, max_repairs)
        b_res["id"] = thm.id
        b_res["family"] = thm.family
        b_res["held_out"] = thm.held_out
        arm_rows["B_morph"].append(b_res)

        # ---------------- Arm C: Direct Lean + Retrieval/Diagnostic Assistance ----------------
        msgs_c = [
            {"role": "system", "content": sys_arm_c},
            {
                "role": "user",
                "content": (
                    f"Prove in Lean 4 ({thm.title}):\n$${thm.tex_statement}$$\n\n"
                    f"Retrieved Mathlib/Lean hint: {thm.arm_c_retrieval_hint}"
                ),
            },
        ]
        c_res = _run_lean_arm(model, msgs_c, lean_ws, max_repairs, assisted_hint=thm.arm_c_retrieval_hint)
        c_res["id"] = thm.id
        c_res["family"] = thm.family
        c_res["held_out"] = thm.held_out
        arm_rows["C_assisted_lean"].append(c_res)

    summaries = {arm: _summarize_arm(rows) for arm, rows in arm_rows.items()}

    # Paired comparisons (B vs A, B vs C)
    n = len(theorems)
    b_only_vs_a = sum(
        1 for i in range(n) if arm_rows["B_morph"][i]["verified"] and not arm_rows["A_direct_lean"][i]["verified"]
    )
    a_only_vs_b = sum(
        1 for i in range(n) if arm_rows["A_direct_lean"][i]["verified"] and not arm_rows["B_morph"][i]["verified"]
    )
    b_only_vs_c = sum(
        1 for i in range(n) if arm_rows["B_morph"][i]["verified"] and not arm_rows["C_assisted_lean"][i]["verified"]
    )
    c_only_vs_b = sum(
        1 for i in range(n) if arm_rows["C_assisted_lean"][i]["verified"] and not arm_rows["B_morph"][i]["verified"]
    )

    return {
        "model": model,
        "theorem_count": n,
        "max_repairs": max_repairs,
        "summaries": summaries,
        "paired_comparisons": {
            "B_morph_vs_A_direct_lean": {
                "B_only": b_only_vs_a,
                "A_only": a_only_vs_b,
                "mcnemar_p": mcnemar_exact_p(b_only_vs_a, a_only_vs_b),
            },
            "B_morph_vs_C_assisted_lean": {
                "B_only": b_only_vs_c,
                "C_only": c_only_vs_b,
                "mcnemar_p": mcnemar_exact_p(b_only_vs_c, c_only_vs_b),
            },
        },
        "arms": arm_rows,
    }


def _run_lean_arm(
    model: str,
    messages: list[dict[str, str]],
    lean_ws: Path,
    max_repairs: int,
    assisted_hint: str | None,
) -> dict[str, Any]:
    in_tok = out_tok = 0
    inf_s = comp_s = 0.0
    first_ok = verified = False
    fail_cat = "none"

    for turn in range(max_repairs + 1):
        raw, pt, et, dt = query_ollama(model, messages)
        in_tok += pt
        out_tok += et
        inf_s += dt
        code = extract_code(raw, "lean")
        ok, _, cat, err, cs = verify_lean_snippet(code, lean_ws)
        comp_s += cs
        fail_cat = cat
        if ok:
            if turn == 0:
                first_ok = True
            verified = True
            break
        if turn < max_repairs:
            messages.append({"role": "assistant", "content": raw})
            hint_extra = f"\nHint reminder: {assisted_hint}" if assisted_hint else ""
            messages.append(
                {
                    "role": "user",
                    "content": f"Lean 4 rejected your proof ({cat}):\n{err}{hint_extra}\nReturn ONLY the fixed ```lean ... ``` block.",
                }
            )

    return {
        "first_pass": first_ok,
        "verified": verified,
        "certified_statement": False,  # Direct Lean has no independent source-statement certificate
        "input_tokens": in_tok,
        "output_tokens": out_tok,
        "total_tokens": in_tok + out_tok,
        "inference_s": round(inf_s, 3),
        "compile_s": round(comp_s, 3),
        "wall_s": round(inf_s + comp_s, 3),
        "failure_category": "none" if verified else fail_cat,
    }


def _run_morph_arm(
    model: str,
    messages: list[dict[str, str]],
    thm: ExpTheorem,
    compiler: MorphCompiler,
    max_repairs: int,
) -> dict[str, Any]:
    in_tok = out_tok = 0
    inf_s = comp_s = 0.0
    first_ok = verified = certified_stmt = False
    fail_cat = "none"

    for turn in range(max_repairs + 1):
        raw, pt, et, dt = query_ollama(model, messages)
        in_tok += pt
        out_tok += et
        inf_s += dt
        py_code = extract_code(raw, "python")

        t0 = time.perf_counter()
        res = compiler.compile_and_verify(
            proof_source=py_code,
            proof_frontend="python",
            proof_filename=f"{thm.id}_{turn}.py",
            statement_source=thm.tex_statement,
            statement_frontend="tex",
            statement_filename=f"{thm.id}.tex",
            verify=True,
        )
        comp_s += time.perf_counter() - t0

        if res.status == ProofStatus.PROVED:
            if turn == 0:
                first_ok = True
            verified = True
            certified_stmt = bool(
                res.trust_stages.semantically_certified
                and res.statement_check
                and res.statement_check.equivalence_certified
            )
            fail_cat = "none"
            break

        codes = [d.code for d in res.diagnostics]
        if any("SYNTAX" in c or "UNSUPPORTED" in c or "MISSING_CONCLUSION" in c for c in codes):
            fail_cat = "syntax_error"
        elif "STATEMENT_MISMATCH" in codes:
            fail_cat = "statement_mismatch"
        elif "MISSING_PROOF_OBLIGATION" in codes:
            fail_cat = "missing_obligation"
        else:
            fail_cat = "tactic_or_type_failure"

        if turn < max_repairs:
            payload = res.to_dict()
            payload["local_repair_requests"] = [r.to_dict() for r in build_local_repair_requests(res)]
            for d in payload["diagnostics"]:
                d["lean_message"] = None
            math_fb = format_human_explanation(payload)
            messages.append({"role": "assistant", "content": raw})
            messages.append(
                {
                    "role": "user",
                    "content": (
                        "Your MORPH Python proof did not verify. Fix ONLY the reported issue and return "
                        "ONLY a ```python ... ``` code block:\n\n" + math_fb
                    ),
                }
            )

    return {
        "first_pass": first_ok,
        "verified": verified,
        "certified_statement": certified_stmt,
        "input_tokens": in_tok,
        "output_tokens": out_tok,
        "total_tokens": in_tok + out_tok,
        "inference_s": round(inf_s, 3),
        "compile_s": round(comp_s, 3),
        "wall_s": round(inf_s + comp_s, 3),
        "failure_category": fail_cat,
    }


def _summarize_arm(rows: list[dict[str, Any]]) -> dict[str, Any]:
    n = len(rows)
    fp = sum(1 for r in rows if r["first_pass"])
    ver = sum(1 for r in rows if r["verified"])
    cert = sum(1 for r in rows if r["certified_statement"])
    ho_rows = [r for r in rows if r["held_out"]]
    ho_ver = sum(1 for r in ho_rows if r["verified"])
    fail_counts: dict[str, int] = {}
    for r in rows:
        fc = r["failure_category"]
        if fc != "none":
            fail_counts[fc] = fail_counts.get(fc, 0) + 1
    return {
        "n": n,
        "first_pass": fp,
        "first_pass_rate": round(fp / n, 4) if n else 0.0,
        "first_pass_ci95": list(wilson_ci_95(fp, n)),
        "verified": ver,
        "verified_rate": round(ver / n, 4) if n else 0.0,
        "verified_ci95": list(wilson_ci_95(ver, n)),
        "held_out_verified": ho_ver,
        "held_out_total": len(ho_rows),
        "certified_statement": cert,
        "input_tokens": sum(r["input_tokens"] for r in rows),
        "output_tokens": sum(r["output_tokens"] for r in rows),
        "total_tokens": sum(r["total_tokens"] for r in rows),
        "inference_s": round(sum(r["inference_s"] for r in rows), 2),
        "compile_s": round(sum(r["compile_s"] for r in rows), 2),
        "wall_s": round(sum(r["wall_s"] for r in rows), 2),
        "failure_categories": fail_counts,
    }


def run_controlled_experiment(
    repo_root: Path,
    models: list[str],
    seed: int = 42,
    max_repairs: int = 1,
) -> dict[str, Any]:
    theorems = list(THEOREMS_40)
    rng = random.Random(seed)
    rng.shuffle(theorems)

    astop_before = sample_astop()
    per_model: list[dict[str, Any]] = []
    for m in models:
        per_model.append(run_model_experiment(repo_root, m, theorems, max_repairs=max_repairs))
    astop_after = sample_astop()

    report = {
        "experiment": "MORPH Round 3 Controlled Multi-Model 3-Arm Blind Benchmark",
        "seed": seed,
        "theorem_count": len(theorems),
        "held_out_count": sum(1 for t in theorems if t.held_out),
        "randomized_order": [t.id for t in theorems],
        "controls": {
            "temperature": 0.1,
            "seed": seed,
            "num_predict": 384,
            "max_repairs": max_repairs,
            "lean_timeout_s": 30,
        },
        "models": per_model,
        "astop_telemetry": {
            "before": astop_before,
            "after": astop_after,
        },
    }
    out = repo_root / "benchmarks" / "controlled_experiment_results.json"
    out.write_text(json.dumps(report, indent=2), encoding="utf-8")
    return report


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    rep = run_controlled_experiment(
        root,
        models=["llama3.1:8b", "qwen3.5:9b"],
        seed=42,
        max_repairs=1,
    )
    for m in rep["models"]:
        print(f"=== MODEL: {m['model']} (N={m['theorem_count']}) ===")
        for arm, s in m["summaries"].items():
            print(
                f"  {arm:16s} | fp={s['first_pass']:2d}/{s['n']} | ver={s['verified']:2d}/{s['n']} "
                f"CI95={s['verified_ci95']} | cert={s['certified_statement']:2d} | "
                f"held_out={s['held_out_verified']}/{s['held_out_total']} | "
                f"toks={s['total_tokens']} | wall={s['wall_s']}s"
            )
        print("  PAIRED:", m["paired_comparisons"])
