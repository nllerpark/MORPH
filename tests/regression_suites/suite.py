"""Reusable positive and negative compiler regression cases."""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class PositiveRegressionCase:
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


POSITIVE_REGRESSION_CASES: list[PositiveRegressionCase] = [
    PositiveRegressionCase(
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
    PositiveRegressionCase(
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
    PositiveRegressionCase(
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
    PositiveRegressionCase(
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
    PositiveRegressionCase(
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
    PositiveRegressionCase(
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
    PositiveRegressionCase(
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
    PositiveRegressionCase(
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
    PositiveRegressionCase(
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
    PositiveRegressionCase(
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
    PositiveRegressionCase(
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
    PositiveRegressionCase(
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
