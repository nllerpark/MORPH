# Suite C — Independent Held-Out Evaluation

Problems here must never be used during compiler development (no prompt
tuning, no lowering-rule debugging against them).

Protocol:

1. Construct the held-out set before touching the compiler for the round.
2. Freeze the compiler (record commit SHA) before evaluation.
3. Evaluate the frozen compiler once; report every example, including
   failures and unsupported cases, as part of the denominator.
4. Do not modify lowering rules in response to held-out failures and report
   the modified result as independent; any post-hoc fix requires a new
   held-out set and a new evaluation.
5. Preserve raw outputs, receipts, and diagnostics.

Status: no Round 7 held-out set exists yet. The Round 4 held-out set (H01–H20,
`benchmarks/round4_experiment.py`) is historically consumed — it informed
Round 4 development decisions and cannot be reused as an independent set.
A fresh Round 7 Suite C set must be constructed and frozen first.
