"""Mathlib-backed compiler regression cases; not an official model benchmark."""

from __future__ import annotations

from dataclasses import dataclass



@dataclass(frozen=True)
class MathlibRegressionCase:
    id: str
    category: str
    title: str
    python_proof: str


MATHLIB_REGRESSION_CASES: list[MathlibRegressionCase] = [
    MathlibRegressionCase(
        id="A",
        category="Linear algebra and linear maps",
        title="Linear map preserves linear combinations",
        python_proof="""
def bench_ML_A_linear_map(T: LinearMap[Real, VecSpace, VecSpaceW], a: Real, b: Real, x: VecSpace, y: VecSpace) -> Prop:
    h1 = have(T(smul(a, x) + smul(b, y)) == smul(a, T(x)) + smul(b, T(y)))
    return T(smul(a, x) + smul(b, y)) == smul(a, T(x)) + smul(b, T(y))
""",
    ),
    MathlibRegressionCase(
        id="B",
        category="Matrix multiplication and determinants",
        title="General n x n determinant multiplicativity over integers",
        python_proof="""
def bench_ML_B_matrix_det(n: Nat, A: Matrix[n, Int], B: Matrix[n, Int]) -> Prop:
    h1 = have(det(A * B) == det(A) * det(B))
    return det(A * B) == det(A) * det(B)
""",
    ),
    MathlibRegressionCase(
        id="C",
        category="Inner product spaces",
        title="Real inner product bilinearity in left argument",
        python_proof="""
def bench_ML_C_inner_product(x: InnerSpace, y: InnerSpace, z: InnerSpace) -> Prop:
    h1 = have(inner(x + y, z) == inner(x, z) + inner(y, z))
    return inner(x + y, z) == inner(x, z) + inner(y, z)
""",
    ),
    MathlibRegressionCase(
        id="D",
        category="Cauchy-Schwarz inequalities",
        title="Real Cauchy-Schwarz inequality in arbitrary inner product space",
        python_proof="""
def bench_ML_D_cauchy_schwarz(x: InnerSpace, y: InnerSpace) -> Prop:
    h1 = have(abs(inner(x, y)) <= norm(x) * norm(y))
    return abs(inner(x, y)) <= norm(x) * norm(y)
""",
    ),
    MathlibRegressionCase(
        id="E",
        category="Orthogonal projections",
        title="Orthogonal projection onto complete subspace is symmetric",
        python_proof="""
def bench_ML_E_orth_proj(K: Subspace[InnerSpace], x: InnerSpace, y: InnerSpace) -> Prop:
    h1 = have(inner(proj(K, x), y) == inner(x, proj(K, y)))
    return inner(proj(K, x), y) == inner(x, proj(K, y))
""",
    ),
    MathlibRegressionCase(
        id="F",
        category="Operator norm inequalities",
        title="Submultiplicativity of continuous linear operator norm",
        python_proof="""
def bench_ML_F_op_norm(S: BoundedLinearMap[NormedSpaceF, NormedSpaceG], T: BoundedLinearMap[NormedSpace, NormedSpaceF]) -> Prop:
    h1 = have(op_norm(comp(S, T)) <= op_norm(S) * op_norm(T))
    return op_norm(comp(S, T)) <= op_norm(S) * op_norm(T)
""",
    ),
    MathlibRegressionCase(
        id="G",
        category="Finite-dimensional spectral arguments",
        title="Eigenvectors of a symmetric operator with distinct eigenvalues are orthogonal",
        python_proof="""
def bench_ML_G_spectral_orth(T: LinearMap[Real, FinInnerSpace, FinInnerSpace], u: FinInnerSpace, v: FinInnerSpace, lam: Real, mu: Real) -> Prop:
    hsym = assume(is_symmetric(T))
    hu = assume(T(u) == smul(lam, u))
    hv = assume(T(v) == smul(mu, v))
    hne = assume(lam != mu)
    h1 = have(inner(T(u), v) == inner(u, T(v)), using=[hsym])
    h2 = have(lam * inner(u, v) == mu * inner(u, v), using=[h1, hu, hv])
    h3 = have(inner(u, v) == 0, using=[h2, hne])
    return inner(u, v) == 0
""",
    ),
    MathlibRegressionCase(
        id="H",
        category="Group homomorphisms",
        title="Group homomorphism preserves division x * y^(-1)",
        python_proof="""
def bench_ML_H_group_hom(f: GroupHom[GroupG, GroupH], x: GroupG, y: GroupG) -> Prop:
    h1 = have(f(x * inv(y)) == f(x) * inv(f(y)))
    return f(x * inv(y)) == f(x) * inv(f(y))
""",
    ),
    MathlibRegressionCase(
        id="I",
        category="Ring and field identities",
        title="Binomial cube identity in an arbitrary commutative ring",
        python_proof="""
def bench_ML_I_ring_identity(a: RingR, b: RingR) -> Prop:
    h1 = have((a + b) ** 3 == a ** 3 + 3 * a ** 2 * b + 3 * a * b ** 2 + b ** 3, by="ring")
    return (a + b) ** 3 == a ** 3 + 3 * a ** 2 * b + 3 * a * b ** 2 + b ** 3
""",
    ),
    MathlibRegressionCase(
        id="J",
        category="Modular arithmetic and congruences",
        title="Multiplicative compatibility of integer modular congruences",
        python_proof="""
def bench_ML_J_mod_arith(a: Int, b: Int, c: Int, d: Int, n: Int) -> Prop:
    h1 = assume(congr_mod(a, b, n))
    h2 = assume(congr_mod(c, d, n))
    h3 = have(congr_mod(a * c, b * d, n), using=[h1, h2])
    return congr_mod(a * c, b * d, n)
""",
    ),
    MathlibRegressionCase(
        id="K",
        category="Limits and continuity",
        title="Sum of convergent sequences converges to sum of limits",
        python_proof="""
def bench_ML_K_limits(f: Fn[Nat, Real], g: Fn[Nat, Real], L1: Real, L2: Real) -> Prop:
    hf = assume(tendsto_at_top(f, L1))
    hg = assume(tendsto_at_top(g, L2))
    h1 = have(tendsto_at_top(lambda k: f(k) + g(k), L1 + L2), using=[hf, hg])
    return tendsto_at_top(lambda k: f(k) + g(k), L1 + L2)
""",
    ),
    MathlibRegressionCase(
        id="L",
        category="Finite sums and quantitative bounds",
        title="Uniform upper bound on a finite real sum over range n",
        python_proof="""
def bench_ML_L_fin_sum_bound(n: Nat, f: Fn[Nat, Real], c: Real) -> Prop:
    hb = assume(forall(i, Nat, implies(i < n, f(i) <= c)))
    h1 = have(fin_sum_range(n, lambda i: f(i)) <= real_cast(n) * c, using=[hb])
    return fin_sum_range(n, lambda i: f(i)) <= real_cast(n) * c
""",
    ),
    MathlibRegressionCase(
        id="M",
        category="Measure-theoretic elementary statements",
        title="Monotonicity of a measure under set inclusion",
        python_proof="""
def bench_ML_M_measure_mono(mu: Measure[MeasSpaceX], A: Set[MeasSpaceX], B: Set[MeasSpaceX]) -> Prop:
    hsub = assume(subset(A, B))
    h1 = have(mu(A) <= mu(B), using=[hsub])
    return mu(A) <= mu(B)
""",
    ),
    MathlibRegressionCase(
        id="N",
        category="Complex arithmetic",
        title="Complex conjugation distributes over addition",
        python_proof="""
def bench_ML_N_complex_arith(z: Complex, w: Complex) -> Prop:
    h1 = have(conj(z + w) == conj(z) + conj(w))
    return conj(z + w) == conj(z) + conj(w)
""",
    ),
    MathlibRegressionCase(
        id="O",
        category="Structured induction",
        title="Exponential strictly dominates linear: n < 2^n by induction",
        python_proof="""
def bench_ML_O_induction(n: Nat) -> Prop:
    with induction(n):
        with base_case():
            h0 = have(0 < 2 ** 0, by="norm_num")
        with inductive_step() as (k, ih):
            h1 = have(k + 1 < 2 ** (k + 1), using=[ih], by="omega")
    return n < 2 ** n
""",
    ),
    # Additional regression cases.
    MathlibRegressionCase(
        id="N1",
        category="Matrix trace commutativity",
        title="Trace of matrix product is cyclic: tr(AB) = tr(BA)",
        python_proof="""
def regression_ML_N1_trace_comm(n: Nat, A: Matrix[n, Int], B: Matrix[n, Int]) -> Prop:
    h1 = have(trace(A * B) == trace(B * A))
    return trace(A * B) == trace(B * A)
""",
    ),
    MathlibRegressionCase(
        id="N2",
        category="Operator pointwise norm bound",
        title="Pointwise boundedness of continuous linear operator",
        python_proof="""
def regression_ML_N2_op_pointwise(T: BoundedLinearMap[NormedSpace, NormedSpaceF], x: NormedSpace) -> Prop:
    h1 = have(norm(T(x)) <= op_norm(T) * norm(x))
    return norm(T(x)) <= op_norm(T) * norm(x)
""",
    ),
    MathlibRegressionCase(
        id="N3",
        category="Continuity of sum",
        title="Sum of continuous real functions is continuous",
        python_proof="""
def regression_ML_N3_continuous_add(f: Fn[Real, Real], g: Fn[Real, Real]) -> Prop:
    hf = assume(continuous(f))
    hg = assume(continuous(g))
    h1 = have(continuous(lambda x: f(x) + g(x)), using=[hf, hg])
    return continuous(lambda x: f(x) + g(x))
""",
    ),
    MathlibRegressionCase(
        id="N4",
        category="Measure finite subadditivity",
        title="Measure of union bounded by sum of measures",
        python_proof="""
def regression_ML_N4_measure_union(mu: Measure[MeasSpaceX], A: Set[MeasSpaceX], B: Set[MeasSpaceX]) -> Prop:
    h1 = have(mu(union(A, B)) <= mu(A) + mu(B))
    return mu(union(A, B)) <= mu(A) + mu(B)
""",
    ),
    MathlibRegressionCase(
        id="N5",
        category="Complex difference of squares",
        title="Difference of squares over Complex field",
        python_proof="""
def regression_ML_N5_complex_diff_sq(z: Complex, w: Complex) -> Prop:
    h1 = have((z + w) * (z - w) == z ** 2 - w ** 2, by="ring")
    return (z + w) * (z - w) == z ** 2 - w ** 2
""",
    ),
]
