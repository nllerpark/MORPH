"""Reusable compiler regression cases for selected research mathematics."""

from __future__ import annotations

from dataclasses import dataclass



@dataclass(frozen=True)
class ResearchRegressionCase:
    id: str
    area: str
    title: str
    python_proof: str


RESEARCH_REGRESSION_CASES: list[ResearchRegressionCase] = [
    ResearchRegressionCase(
        id="R1",
        area="Finite-dimensional Hilbert spaces",
        title="Parallelogram law in finite-dimensional real Hilbert space",
        python_proof="""
def research_R1_hilbert_parallelogram(x: FinInnerSpace, y: FinInnerSpace) -> Prop:
    h1 = have(norm(x + y) ** 2 + norm(x - y) ** 2 == 2 * norm(x) ** 2 + 2 * norm(y) ** 2)
    return h1
""",
    ),
    ResearchRegressionCase(
        id="R2",
        area="Orthogonal decompositions",
        title="Orthogonal projection decomposition x = P_K(x) + (x - P_K(x))",
        python_proof="""
def research_R2_orth_decomp(K: Subspace[InnerSpace], x: InnerSpace) -> Prop:
    h1 = have(x == proj(K, x) + (x - proj(K, x)))
    return h1
""",
    ),
    ResearchRegressionCase(
        id="R3",
        area="Operator inequalities",
        title="Operator norm triangle inequality ||S + T|| <= ||S|| + ||T||",
        python_proof="""
def research_R3_op_triangle(S: BoundedLinearMap[NormedSpace, NormedSpaceF], T: BoundedLinearMap[NormedSpace, NormedSpaceF]) -> Prop:
    h1 = have(op_norm(S + T) <= op_norm(S) + op_norm(T))
    return h1
""",
    ),
    ResearchRegressionCase(
        id="R4",
        area="Positive semidefinite matrices",
        title="Gram matrix A^H * A is positive semidefinite over R",
        python_proof="""
def research_R4_psd_gram(n: Nat, A: Matrix[n, Real]) -> Prop:
    h1 = have(pos_semidef(conj_transpose(A) * A))
    return h1
""",
    ),
    ResearchRegressionCase(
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
    ResearchRegressionCase(
        id="R6",
        area="Determinant bounds and identities",
        title="Determinant of transpose-product det(A^T * B) = det(A) * det(B)",
        python_proof="""
def research_R6_det_transpose_mul(n: Nat, A: Matrix[n, Int], B: Matrix[n, Int]) -> Prop:
    h1 = have(det(transpose(A) * B) == det(A) * det(B))
    return h1
""",
    ),
    ResearchRegressionCase(
        id="R7",
        area="Norm estimates",
        title="Reverse triangle inequality | ||x|| - ||y|| | <= ||x - y||",
        python_proof="""
def research_R7_reverse_triangle(x: NormedSpace, y: NormedSpace) -> Prop:
    h1 = have(abs(norm(x) - norm(y)) <= norm(x - y))
    return h1
""",
    ),
    ResearchRegressionCase(
        id="R8",
        area="Exact rational certificates",
        title="Exact rational bound (1/2)^2 + (1/3)^2 < 1/2 verified by norm_num",
        python_proof="""
def research_R8_exact_rat_cert() -> Prop:
    h1 = have(Rat(1, 2) ** 2 + Rat(1, 3) ** 2 < Rat(1, 2), by="norm_num")
    return h1
""",
    ),
    ResearchRegressionCase(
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
    ResearchRegressionCase(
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
