"""MORPH Round 1 End-to-End Benchmark Suite (Categories A–L + Negative Tests).

Every positive benchmark includes:
- Python proof source
- TeX theorem statement
- Optional Controlled Mathematical Discourse source (testing frontend independence)
- Normalized Typed Proof IR
- Generated Lean 4 source
- Actual Lean 4.36.0 compiler verification
- Strict `#print axioms` & forbidden-token audit
- Exact Statement Preservation check
"""

from __future__ import annotations

import json
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from src.morph.diagnostics import ProofStatus
from src.morph.pipeline import MorphCompiler


@dataclass(frozen=True)
class BenchmarkCase:
    id: str
    category: str
    title: str
    tex_statement: str
    python_proof: str
    discourse_proof: str | None = None


@dataclass(frozen=True)
class NegativeCase:
    id: str
    title: str
    expected_codes: tuple[str, ...]
    proof_source: str
    proof_frontend: str = "python"
    statement_source: str | None = None
    statement_frontend: str = "tex"


POSITIVE_BENCHMARKS: list[BenchmarkCase] = [
    BenchmarkCase(
        id="A",
        category="Polynomial identities",
        title="Square of difference identity",
        tex_statement=r"\forall a, b \in \mathbb{R}, (a - b)^2 = a^2 - 2ab + b^2",
        python_proof="""
def bench_A_poly_identity(a: Real, b: Real) -> Prop:
    h1 = have((a - b) ** 2 == a ** 2 - 2 * a * b + b ** 2, by="ring")
    return (a - b) ** 2 == a ** 2 - 2 * a * b + b ** 2
""",
        discourse_proof="""
Theorem bench_A_poly_identity:
Let a, b in Real.
Goal: (a - b)^2 = a^2 - 2*a*b + b^2.
Therefore h1: (a - b)^2 = a^2 - 2*a*b + b^2.
QED.
""",
    ),
    BenchmarkCase(
        id="B",
        category="Elementary real inequalities",
        title="Two-variable AM-GM inequality",
        tex_statement=r"\forall a, b \in \mathbb{R}, 2ab \le a^2 + b^2",
        python_proof="""
def bench_B_real_ineq(a: Real, b: Real) -> Prop:
    h1 = have(0 <= (a - b) ** 2)
    h2 = have((a - b) ** 2 == a ** 2 - 2 * a * b + b ** 2)
    h3 = have(0 <= a ** 2 - 2 * a * b + b ** 2, using=[h1, h2])
    h4 = have(2 * a * b <= a ** 2 + b ** 2, using=[h3])
    return 2 * a * b <= a ** 2 + b ** 2
""",
        discourse_proof="""
Theorem bench_B_real_ineq:
Let a, b in Real.
Goal: 2*a*b <= a^2 + b^2.
By theorem sq_nonneg(a - b), h1: 0 <= (a - b)^2.
Have h2: (a - b)^2 = a^2 - 2*a*b + b^2.
Since h1, h2, h3: 0 <= a^2 - 2*a*b + b^2.
Since h3, h4: 2*a*b <= a^2 + b^2.
QED.
""",
    ),
    BenchmarkCase(
        id="C",
        category="Rational arithmetic",
        title="Rational division cancellation under nonzero denominator",
        tex_statement=r"\forall a, b \in \mathbb{Q}, b \neq 0 \implies \frac{a}{b} \cdot b = a",
        python_proof="""
def bench_C_rational_arith(a: Rat, b: Rat) -> Prop:
    hb = assume(b != 0)
    h1 = have((a / b) * b == a, using=[hb], by="field_simp")
    return (a / b) * b == a
""",
    ),
    BenchmarkCase(
        id="D",
        category="Integer arithmetic",
        title="Linear integer monotonicity and parity separation",
        tex_statement=r"\forall n \in \mathbb{Z}, 2n + 1 \neq 2n",
        python_proof="""
def bench_D_integer_arith(n: Int) -> Prop:
    h1 = have(2 * n + 1 != 2 * n, by="omega")
    return 2 * n + 1 != 2 * n
""",
    ),
    BenchmarkCase(
        id="E",
        category="Quantified propositions",
        title="Additive inverse existence over integers",
        tex_statement=r"\forall x \in \mathbb{Z}, \exists y \in \mathbb{Z}, x + y = 0",
        python_proof="""
def bench_E_quantified(x: Int) -> Prop:
    h1 = have(exists(y, Int, x + y == 0), witness=-x)
    return exists(y, Int, x + y == 0)
""",
    ),
    BenchmarkCase(
        id="F",
        category="Implications and conjunctions",
        title="Conjunction commutativity implication",
        tex_statement=r"\forall P, Q : \mathrm{Prop}, (P \land Q) \implies (Q \land P)",
        python_proof="""
def bench_F_implication_conj(P: Prop, Q: Prop) -> Prop:
    h = assume(P and Q)
    h1 = have(Q and P, using=[h])
    return Q and P
""",
    ),
    BenchmarkCase(
        id="G",
        category="Scoped case analysis",
        title="Nonnegativity of squares via explicit sign case split",
        tex_statement=r"\forall x \in \mathbb{R}, 0 \le x^2",
        python_proof="""
def bench_G_case_analysis(x: Real) -> Prop:
    with case_split(0 <= x, proves=(0 <= x ** 2)):
        with case_pos() as hpos:
            h_mul = have(0 <= x * x, using=[hpos, hpos])
            h_res = have(0 <= x ** 2, using=[h_mul])
        with case_neg() as hneg:
            h_neg = have(0 <= -x, using=[hneg])
            h_mul2 = have(0 <= (-x) * (-x), using=[h_neg, h_neg])
            h_res2 = have(0 <= x ** 2, using=[h_mul2])
    return 0 <= x ** 2
""",
    ),
    BenchmarkCase(
        id="H",
        category="Explicit theorem composition",
        title="Composing am_gm_two and add_sq_expand to prove 4ab <= (a+b)^2",
        tex_statement=r"\forall a, b \in \mathbb{R}, 4ab \le (a + b)^2",
        python_proof="""
def bench_H_theorem_composition(a: Real, b: Real) -> Prop:
    h1 = by_theorem("am_gm_two", a, b, proves=(2 * a * b <= a ** 2 + b ** 2))
    h2 = by_theorem("add_sq_expand", a, b, proves=((a + b) ** 2 == a ** 2 + 2 * a * b + b ** 2))
    h3 = have(4 * a * b <= (a + b) ** 2, using=[h1, h2])
    return 4 * a * b <= (a + b) ** 2
""",
    ),
    BenchmarkCase(
        id="I",
        category="Finite sums",
        title="Gauss finite sum closed form",
        tex_statement=r"\forall n \in \mathbb{N}, 2 \sum_{i=0}^{n} i = n(n + 1)",
        python_proof="""
def bench_I_finite_sums(n: Nat) -> Prop:
    h1 = by_theorem("gauss_sum_nat", n, proves=(2 * fin_sum(n, lambda i: i) == n * (n + 1)))
    return 2 * fin_sum(n, lambda i: i) == n * (n + 1)
""",
    ),
    BenchmarkCase(
        id="J",
        category="Basic induction",
        title="Gauss sum proved directly by structural induction on n",
        tex_statement=r"\forall n \in \mathbb{N}, 2 \sum_{i=0}^{n} i = n(n + 1)",
        python_proof="""
def bench_J_induction(n: Nat) -> Prop:
    with induction(n):
        with base_case():
            h0 = have(2 * fin_sum(0, lambda i: i) == 0 * (0 + 1))
        with inductive_step() as (k, ih):
            h_step = have(2 * fin_sum(k + 1, lambda i: i) == (k + 1) * ((k + 1) + 1), using=[ih])
    return 2 * fin_sum(n, lambda i: i) == n * (n + 1)
""",
    ),
    BenchmarkCase(
        id="K",
        category="Matrix identities",
        title="2x2 determinant multiplicativity over integers",
        tex_statement=r"\forall A, B \in \mathrm{Mat2}(\mathbb{Z}), \det(A B) = \det(A) \det(B)",
        python_proof="""
def bench_K_matrix_det(A: Mat2[Int], B: Mat2[Int]) -> Prop:
    h1 = by_theorem("det_mul", A, B, proves=(det(A * B) == det(A) * det(B)))
    return det(A * B) == det(A) * det(B)
""",
    ),
    BenchmarkCase(
        id="L",
        category="Exact computational certificates",
        title="Exact Pythagorean triple certificate verified by kernel decide",
        tex_statement=r"17^2 + 144^2 = 145^2",
        python_proof="""
def bench_L_exact_cert() -> Prop:
    h1 = certify(17 ** 2 + 144 ** 2 == 145 ** 2)
    return 17 ** 2 + 144 ** 2 == 145 ** 2
""",
    ),
]


NEGATIVE_TESTS: list[NegativeCase] = [
    NegativeCase(
        id="N1",
        title="False theorem rejected by Lean kernel",
        expected_codes=("UNRESOLVED_INFERENCE", "LEAN_VERIFICATION_ERROR"),
        statement_source=r"\forall x \in \mathbb{Z}, x + 1 = x",
        proof_source="""
def neg_false_theorem(x: Int) -> Prop:
    h1 = have(x + 1 == x, by="omega")
    return x + 1 == x
""",
    ),
    NegativeCase(
        id="N2",
        title="Missing nonzero denominator assumption produces explicit obligation",
        expected_codes=("MISSING_PROOF_OBLIGATION",),
        statement_source=r"\forall a, b \in \mathbb{Q}, \frac{a}{b} \cdot b = a",
        proof_source="""
def neg_missing_assumption(a: Rat, b: Rat) -> Prop:
    h1 = have((a / b) * b == a)
    return (a / b) * b == a
""",
    ),
    NegativeCase(
        id="N3",
        title="Invalid type (adding Bool and Int) rejected by typechecker",
        expected_codes=("TYPE_MISMATCH",),
        proof_source="""
def neg_invalid_type(x: Int, flag: Bool) -> Prop:
    h1 = have(x + flag == x)
    return x + flag == x
""",
    ),
    NegativeCase(
        id="N4",
        title="Invalid scope (referencing sibling case branch hypothesis) rejected",
        expected_codes=("INVALID_SCOPE",),
        proof_source="""
def neg_invalid_scope(x: Int) -> Prop:
    with case_split(0 <= x, proves=(0 <= x * x)):
        with case_pos() as hpos:
            h_only_pos = have(0 <= x, using=[hpos])
        with case_neg() as hneg:
            h_illegal = have(0 <= x, using=[h_only_pos])
    return 0 <= x * x
""",
    ),
    NegativeCase(
        id="N5",
        title="Unsupported operation (arbitrary Python call / float) rejected",
        expected_codes=("UNSUPPORTED_OPERATION", "FLOAT_IN_PROOF"),
        proof_source="""
def neg_unsupported_op(x: Real) -> Prop:
    y = open("/etc/passwd")
    return x == x
""",
    ),
    NegativeCase(
        id="N6",
        title="Ambiguous TeX (unbound variables without domain) rejected",
        expected_codes=("AMBIGUOUS_TEX",),
        proof_frontend="tex",
        proof_source=r"a^2 + b^2 \ge 2ab",
    ),
    NegativeCase(
        id="N7",
        title="Numerical evidence masquerading as universal proof rejected",
        expected_codes=("NUMERICAL_TESTING_NOT_PROOF",),
        proof_source="""
def neg_numerical_testing(n: Nat) -> Prop:
    for i in range(100):
        assert i + 0 == i
    return n + 0 == n
""",
    ),
]


def run_benchmark_suite(repo_root: Path, emit_dir: Path | None = None) -> dict[str, Any]:
    """Execute all positive benchmarks A–L and negative tests N1–N7."""
    compiler = MorphCompiler(repo_root)
    pos_results: list[dict[str, Any]] = []
    neg_results: list[dict[str, Any]] = []

    if emit_dir is not None:
        emit_dir.mkdir(parents=True, exist_ok=True)

    for case in POSITIVE_BENCHMARKS:
        out_lean = (emit_dir / f"Bench_{case.id}.lean") if emit_dir else None
        res = compiler.compile_and_verify(
            proof_source=case.python_proof,
            proof_frontend="python",
            proof_filename=f"bench_{case.id}.py",
            statement_source=case.tex_statement,
            statement_frontend="tex",
            statement_filename=f"bench_{case.id}.tex",
            verify=True,
            out_lean_path=out_lean,
        )
        entry: dict[str, Any] = {
            "id": case.id,
            "category": case.category,
            "title": case.title,
            "status": res.status.value,
            "statement_preserved": bool(res.statement_check and res.statement_check.preserved),
            "axiom_audit_clean": bool(res.axiom_audit and res.axiom_audit.clean),
            "axioms": res.axiom_audit.axioms if res.axiom_audit else [],
            "repairs_applied": len(res.repairs_applied),
            "lean_file": res.lean_file,
            "diagnostics": [d.to_dict() for d in res.diagnostics],
        }

        if case.discourse_proof is not None:
            d_res = compiler.compile_and_verify(
                proof_source=case.discourse_proof,
                proof_frontend="discourse",
                proof_filename=f"bench_{case.id}.morph",
                statement_source=case.tex_statement,
                statement_frontend="tex",
                statement_filename=f"bench_{case.id}.tex",
                verify=True,
            )
            entry["discourse_status"] = d_res.status.value
            entry["discourse_statement_hash_matches"] = bool(
                res.ir
                and d_res.ir
                and res.ir.canonical_statement_hash() == d_res.ir.canonical_statement_hash()
            )
        pos_results.append(entry)

    for ncase in NEGATIVE_TESTS:
        nres = compiler.compile_and_verify(
            proof_source=ncase.proof_source,
            proof_frontend=ncase.proof_frontend,
            proof_filename=f"neg_{ncase.id}.{ 'tex' if ncase.proof_frontend == 'tex' else 'py' }",
            statement_source=ncase.statement_source,
            statement_frontend=ncase.statement_frontend,
            verify=True,
        )
        codes = [d.code for d in nres.diagnostics]
        matched = any(c in ncase.expected_codes for c in codes)
        rejected_properly = nres.status != ProofStatus.PROVED and matched
        neg_results.append(
            {
                "id": ncase.id,
                "title": ncase.title,
                "status": nres.status.value,
                "rejected_properly": rejected_properly,
                "diagnostic_codes": codes,
                "expected_codes": list(ncase.expected_codes),
            }
        )

    summary = {
        "profile": compiler.registry.profile,
        "positive_total": len(pos_results),
        "positive_proved": sum(1 for r in pos_results if r["status"] == ProofStatus.PROVED.value),
        "negative_total": len(neg_results),
        "negative_rejected": sum(1 for r in neg_results if r["rejected_properly"]),
        "positive": pos_results,
        "negative": neg_results,
    }
    if emit_dir is not None:
        (emit_dir / "benchmark_report.json").write_text(
            json.dumps(summary, indent=2), encoding="utf-8"
        )
    return summary


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    report = run_benchmark_suite(root, emit_dir=root / "benchmarks" / "generated")
    print(json.dumps(report, indent=2))
