"""MORPH Round 3 Research-Level Mathematical Benchmarks (Section 7).

Covers all 10 advanced research-math categories over live Mathlib (`06535612`, `v4.35.0-rc2`):
R1. Finite-dimensional Hilbert space parallelogram law
R2. Orthogonal decomposition identity
R3. Bounded linear operator triangle inequality
R4. Positive semidefinite Gram matrix (`Matrix.PosSemidef (Aᵀ * A)`)
R5. 2x2 Schur complement quadratic-form positivity
R6. Determinant of transpose & triple product (`Matrix (Fin n) (Fin n) ℤ`)
R7. Reverse triangle inequality norm estimate
R8. Exact rational certificate inequality
R9. Linear-combination sequence convergence argument
R10. Modular arithmetic power congruence (`a^k ≡ b^k [ZMOD n]`)
"""

from __future__ import annotations

import json
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from src.morph.diagnostics import ProofStatus
from src.morph.pipeline import MorphCompiler


@dataclass(frozen=True)
class ResearchBenchmark:
    id: str
    area: str
    title: str
    python_proof: str


RESEARCH_BENCHMARKS: list[ResearchBenchmark] = [
    ResearchBenchmark(
        id="R1",
        area="Finite-dimensional Hilbert spaces",
        title="Parallelogram law in finite-dimensional real Hilbert space",
        python_proof="""
def research_R1_hilbert_parallelogram(x: FinInnerSpace, y: FinInnerSpace) -> Prop:
    h1 = have(norm(x + y) ** 2 + norm(x - y) ** 2 == 2 * norm(x) ** 2 + 2 * norm(y) ** 2)
    return h1
""",
    ),
    ResearchBenchmark(
        id="R2",
        area="Orthogonal decompositions",
        title="Orthogonal projection decomposition x = P_K(x) + (x - P_K(x))",
        python_proof="""
def research_R2_orth_decomp(K: Subspace[InnerSpace], x: InnerSpace) -> Prop:
    h1 = have(x == proj(K, x) + (x - proj(K, x)))
    return h1
""",
    ),
    ResearchBenchmark(
        id="R3",
        area="Operator inequalities",
        title="Operator norm triangle inequality ||S + T|| <= ||S|| + ||T||",
        python_proof="""
def research_R3_op_triangle(S: BoundedLinearMap[NormedSpace, NormedSpaceF], T: BoundedLinearMap[NormedSpace, NormedSpaceF]) -> Prop:
    h1 = have(op_norm(S + T) <= op_norm(S) + op_norm(T))
    return h1
""",
    ),
    ResearchBenchmark(
        id="R4",
        area="Positive semidefinite matrices",
        title="Gram matrix A^H * A is positive semidefinite over R",
        python_proof="""
def research_R4_psd_gram(n: Nat, A: Matrix[n, Real]) -> Prop:
    h1 = have(pos_semidef(conj_transpose(A) * A))
    return h1
""",
    ),
    ResearchBenchmark(
        id="R5",
        area="Schur complements",
        title="2x2 Schur complement positivity: a > 0 and ac - b^2 >= 0 implies ax^2 + 2bxy + cy^2 >= 0",
        python_proof="""
def research_R5_schur_complement(a: Real, b: Real, c: Real, x: Real, y: Real) -> Prop:
    ha = assume(0 < a)
    hschur = assume(0 <= a * c - b ** 2)
    h1 = have(a * (a * x ** 2 + 2 * b * x * y + c * y ** 2) == (a * x + b * y) ** 2 + (a * c - b ** 2) * y ** 2, by="ring")
    h2 = have(0 <= (a * x + b * y) ** 2, by="positivity")
    h3 = have(0 <= (a * c - b ** 2) * y ** 2, using=[hschur], by="nlinarith")
    h4 = have(0 <= a * (a * x ** 2 + 2 * b * x * y + c * y ** 2), using=[h1, h2, h3], by="linarith")
    h5 = have(0 <= a * x ** 2 + 2 * b * x * y + c * y ** 2, using=[ha, h4], by="nlinarith")
    return h5
""",
    ),
    ResearchBenchmark(
        id="R6",
        area="Determinant bounds and identities",
        title="Determinant of transpose-product det(A^T * B) = det(A) * det(B)",
        python_proof="""
def research_R6_det_transpose_mul(n: Nat, A: Matrix[n, Int], B: Matrix[n, Int]) -> Prop:
    h1 = have(det(transpose(A) * B) == det(A) * det(B))
    return h1
""",
    ),
    ResearchBenchmark(
        id="R7",
        area="Norm estimates",
        title="Reverse triangle inequality | ||x|| - ||y|| | <= ||x - y||",
        python_proof="""
def research_R7_reverse_triangle(x: NormedSpace, y: NormedSpace) -> Prop:
    h1 = have(abs(norm(x) - norm(y)) <= norm(x - y))
    return h1
""",
    ),
    ResearchBenchmark(
        id="R8",
        area="Exact rational certificates",
        title="Exact rational bound (1/2)^2 + (1/3)^2 < 1/2 verified by norm_num",
        python_proof="""
def research_R8_exact_rat_cert() -> Prop:
    h1 = have(Rat(1, 2) ** 2 + Rat(1, 3) ** 2 < Rat(1, 2), by="norm_num")
    return h1
""",
    ),
    ResearchBenchmark(
        id="R9",
        area="Convergence arguments",
        title="Linear combination c * f(k) + g(k) converges to c * L1 + L2",
        python_proof="""
def research_R9_convergence_linear(f: Fn[Nat, Real], g: Fn[Nat, Real], c: Real, L1: Real, L2: Real) -> Prop:
    hf = assume(tendsto_at_top(f, L1))
    hg = assume(tendsto_at_top(g, L2))
    h1 = have(tendsto_at_top(lambda k: c * f(k) + g(k), c * L1 + L2), using=[hf, hg])
    return h1
""",
    ),
    ResearchBenchmark(
        id="R10",
        area="Valuation and congruence arithmetic",
        title="Power compatibility of modular congruence: a ≡ b [ZMOD n] implies a^k ≡ b^k [ZMOD n]",
        python_proof="""
def research_R10_congruence_pow(a: Int, b: Int, n: Int, k: Nat) -> Prop:
    h = assume(congr_mod(a, b, n))
    h1 = have(congr_mod(a ** k, b ** k, n), using=[h])
    return h1
""",
    ),
]


def run_research_suite(repo_root: Path, emit_dir: Path | None = None) -> dict[str, Any]:
    compiler = MorphCompiler(repo_root, profile="lean-mathlib")
    results: list[dict[str, Any]] = []
    if emit_dir is not None:
        emit_dir.mkdir(parents=True, exist_ok=True)

    for case in RESEARCH_BENCHMARKS:
        out_lean = (emit_dir / f"Research_{case.id}.lean") if emit_dir else None
        res = compiler.compile_and_verify(
            proof_source=case.python_proof,
            proof_frontend="python",
            proof_filename=f"research_{case.id}.py",
            verify=True,
            out_lean_path=out_lean,
        )
        results.append(
            {
                "id": case.id,
                "area": case.area,
                "title": case.title,
                "status": res.status.value,
                "highest_trust_stage": res.trust_stages.highest_stage(),
                "equivalence_certified": bool(res.statement_check and res.statement_check.equivalence_certified),
                "axiom_audit_clean": bool(res.axiom_audit and res.axiom_audit.clean),
                "axioms": res.axiom_audit.axioms if res.axiom_audit else [],
                "lean_file": res.lean_file,
                "diagnostics": [d.to_dict() for d in res.diagnostics if d.severity.value == "error"],
            }
        )

    summary = {
        "env": compiler.env_info.to_dict(),
        "total": len(results),
        "proved": sum(1 for r in results if r["status"] == ProofStatus.PROVED.value),
        "results": results,
    }
    if emit_dir is not None:
        (emit_dir / "research_report.json").write_text(
            json.dumps(summary, indent=2), encoding="utf-8"
        )
    return summary


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    rep = run_research_suite(root, emit_dir=root / "benchmarks" / "research_generated")
    print(f"RESEARCH SUITE: {rep['proved']}/{rep['total']} PROVED")
    for r in rep["results"]:
        print(f"  {r['id']:3s} | {r['status']:6s} | {r['highest_trust_stage']:21s} | iff={r['equivalence_certified']} | {r['title']}")
        if r["diagnostics"]:
            print("    ERR:", r["diagnostics"][0]["message"], "|", r["diagnostics"][0].get("lean_message"))
