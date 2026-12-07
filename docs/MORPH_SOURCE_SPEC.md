# MORPH Mathematical Python Source Language Specification

Write mathematical proofs as a single Python function. Do **not** import external libraries,
do **not** use floating-point numbers (`0.5`), and do **not** use `for`/`while` loops.

## 1. Theorem Signature
```python
def theorem_name(a: Real, b: Real) -> Prop:
    ...
    return <conclusion_proposition_or_proof_handle>
```
Available scalar types: `Nat`, `Int`, `Rat`, `Real`, `Complex`, `Bool`, `Prop`.
Compound types: `Set[T]`, `Mat2[T]`, `Matrix[n, T]`, `Fn[A, B]`.

- Every parameter MUST match the theorem statement's universally quantified variables and types in order.
- If the theorem has NO variables (e.g. `5^2 + 12^2 = 13^2`), write `def theorem_name() -> Prop:`.

## 2. Expressions and Propositions
- Arithmetic: `+`, `-`, `*`, `/`, `**` (exponentiation), unary `-`, `Rat(p, q)` for exact fractions.
- Comparisons: `==`, `!=`, `<`, `<=`, `>`, `>=` (use `==` for mathematical equality `=`).
- Logic: `and`, `or`, `not`, `implies(P, Q)`, `iff(P, Q)`.
- Quantifiers (either form works):
  - `forall(x, Int, body)` or `all(body for x in Int)`
  - `exists(y, Int, body)` or `any(body for y in Int)`
- Finite sums: `fin_sum(n, lambda i: body)` (for `0 <= i <= n`).

## 3. Proof Constructs
- **Assumptions** (ONLY for hypotheses explicitly stated in the theorem, e.g. `b != 0` or `P and Q`):
  ```python
  hb = assume(b != 0)
  ```
  (You may also use `with assume(b != 0) as hb:` or `if b != 0: ... return ...`.)
- **Intermediate steps**:
  ```python
  h1 = have(0 <= (a - b) ** 2)
  h2 = have((a - b) ** 2 == a ** 2 - 2 * a * b + b ** 2)
  h3 = have(2 * a * b <= a ** 2 + b ** 2, using=[h1, h2])
  return h3
  ```
- **Existential witness** (to prove `exists(y, Int, P)`):
  ```python
  h1 = have(exists(y, Int, x + y == 0), witness=-x)
  return h1
  ```
- **Exact concrete arithmetic certificate** (no variables):
  ```python
  h1 = certify(5 ** 2 + 12 ** 2 == 13 ** 2)
  return h1
  ```
- **Scoped case analysis**:
  ```python
  with case_split(0 <= x, proves=(0 <= x ** 2)):
      with case_pos() as hpos:
          h1 = have(0 <= x ** 2, using=[hpos])
      with case_neg() as hneg:
          h2 = have(0 <= x ** 2, using=[hneg])
  return 0 <= x ** 2
  ```
- **Structural induction on `n: Nat`**:
  ```python
  with induction(n):
      with base_case():
          h0 = have(...)
      with inductive_step() as (k, ih):
          h1 = have(..., using=[ih])
  return ...
  ```

## 4. Strict Rules
- Never add extra `assume(...)` hypotheses that are not in the theorem statement.
- Never introduce extra parameters not in the theorem statement.
- Return either the final proof handle (`return h3`) or the exact conclusion proposition.
- Output ONLY a single ```python ... ``` code block containing the `def ... -> Prop:` function.


---

## 5. Round 4 Additions: Compact Prompt Spec & Multi-Paragraph Lambek/DRT Discourse

- **Compact Canonical Python Spec (`docs/MORPH_SOURCE_SPEC_COMPACT.md`)**: Reduces prompt specification size from 2,796 bytes (699 est. tokens) to 832 bytes (208 est. tokens, **-70.24%**) while retaining full zero-distortion coverage of every MORPH Python construct.
- **Rich Mathematical Discourse Frontend (`src/morph/linguistics/`)**: Supports natural-language binder declarations (`Let x be an arbitrary real number.`), anaphoric proof references (`By the preceding inequality`, `By the previous assumption`, `By the same argument`, `In the second case`), strict branch discharge (`DISCHARGED_HYPOTHESIS_REFERENCE`), and explicit quantifier/connective scope ambiguity rejection (`QUANTIFIER_SCOPE_AMBIGUITY`).
- **Partial Division Guard (`DIVISION_NONZERO_OBLIGATION`)**: Unchecked `a / b` emits an explicit nonzero denominator obligation rather than relying on Lean's totalized `x / 0 = 0`.


---

## 6. Round 5 Bidirectional Usage: Decompiling Lean to Controlled Discourse & TeX

MORPH now operates bidirectionally over this specification:
- **Forward**: Python / TeX / Controlled Discourse → Typed Proof IR → Lean 4 Kernel (`./morph verify`)
- **Reverse (zero LLM)**: External Lean 4 / Mathlib `.olean` → Elaborated `Lean.Expr` → Shared MORPH Semantic IR → Controlled Discourse & Levels 1–6 TeX/Markdown (`./morph decompile`, `./morph document`, `./morph roundtrip`, `./morph audit-exposition`, `./morph sync`).
