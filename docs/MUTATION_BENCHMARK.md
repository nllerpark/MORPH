# Mutation Benchmark for Semantic Integrity

The purpose of this benchmark is to evaluate how well MORPH's **Semantic
Integrity Layer** (SIL) detects intentional semantic mutations in the source
program.  Each mutation represents a plausible mistake that could occur during
formalization.

## Mutation categories

| # | Category | Description |
|---|----------|-------------|
| 1 | Missing positivity assumption | Remove a `> 0` assumption on an integer variable. |
| 2 | Missing hypothesis | Omit a required hypothesis in a `let` binding. |
| 3 | Changed quantifier order | Swap the order of `∀` and `∃` quantifiers. |
| 4 | Universal‑to‑existential replacement | Replace `∀ x, P x` with `∃ x, P x`. |
| 5 | Incorrect index range | Alter the bounds of a summation or product. |
| 6 | Strict‑to‑non‑strict inequality | Change `>` to `≥`. |
| 7 | Incorrect limit order | Reverse the order of limits in a double sum. |
| 8 | Trivialized definition | Replace a complex expression with a constant. |
| 9 | Unsatisfiable assumptions | Add contradictory assumptions (`n > 0` and `n < 0`). |
|10 | Circular mathematical assumptions | Define `a` in terms of `b` and `b` in terms of `a`. |
|11 | Incorrect normalization constants | Change a scaling factor in a definition. |
|12 | Loss of uniformity conditions | Remove a uniformity hypothesis required for a theorem. |

## Benchmark procedure

1. **Baseline source** – Write a small Python program that corresponds to a
   mathematically meaningful statement (e.g., `sum_{i=1}^n i`).
2. **Generate Lean** – Run the MORPH translator to produce a Lean file with an
   embedded source fingerprint.
3. **Apply mutation** – Programmatically modify the Python source according to
   one of the categories above.
4. **Re‑translate** – Produce a new Lean file for the mutated source.
5. **Detection** – Use `src.semantic_integrity.verify_fingerprint` to check
   whether the fingerprint matches the original source.  A mismatch indicates a
   detection of the mutation.

Because the SIL relies on the fingerprint, *any* change to the source text will
be detected.  The benchmark therefore measures **syntactic detection** rather
than **semantic reasoning**.  Future extensions will replace the fingerprint with
formal *semantic certificates* that can reason about the impact of mutations on
the mathematical meaning.

## Expected results (prototype)

| Mutation | Detected by SIL? |
|----------|------------------|
| All listed mutations | **Yes** (source text changes) |

The table demonstrates that the current implementation can *guarantee* detection
of any textual alteration.  It does **not** differentiate between harmless and
harmful mutations; that distinction is left to the formal proof obligations in
`SemanticIntegrity.lean`.

## Future extensions

* Replace the fingerprint with a *semantic equivalence proof* that can be checked
  by the Lean kernel.  This would allow the system to accept benign refactorings
  while rejecting semantic‑changing mutations.
* Automate the generation of mutated source programs and integrate the benchmark
  into CI.

