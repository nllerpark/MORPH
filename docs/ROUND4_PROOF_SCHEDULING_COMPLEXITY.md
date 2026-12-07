# MORPH Round 4 — Proof Dependency Width, Peak Live Context & Scheduling Complexity

**Epistemic Status**: `VERIFIED THEOREM` (`src/lean/MorphScheduling.lean`, `src/lean/MorphRepComplexity.lean`) + `IMPLEMENTED ALGORITHM` (`src/morph/passes/context_pressure_scheduling.py`)

## 1. Formal Definitions

Let $G = (V, E)$ be the scoped proof dependency DAG within a single lexical block (explicit, implicit, and metavariable dependencies). For any admissible topological schedule $\sigma = [v_1, \dots, v_n]$:

- **Liveness**: Step $v_j$ ($j \le i$) is *live* after step $i$ iff $\exists k > i$ such that $(v_j, v_k) \in E$.
- **Live Context Count**: $\mathrm{live}(\sigma, i) = |\{j \le i : v_j \text{ is live after } i\}|$.
- **Peak Live Context** (`Morph.Complexity.peakLiveContext`):
  $$\mathrm{peakLiveContext}(G, \sigma) = \max_{1 \le i \le n} \mathrm{live}(\sigma, i).$$
- **Dependency Depth & Width**: `dep_depth` = length of longest directed dependency chain; `dep_width` = maximum topological level width (an antichain lower bound on simultaneous dependencies when a final node merges independent branches).

## 2. Machine-Checked Results

1. **`VERIFIED THEOREM` (`Morph.Scheduling.scoped_block_scheduling_invariance`, Round 3)**: Every admissible permutation within a lexical scope preserves proof validity without cross-branch hypothesis leakage.
2. **`VERIFIED THEOREM` (`Morph.Complexity.context_pressure_scheduling_reduction`, Round 4)**: Exhibits an explicit 4-node independent-chain proof DAG (`exA1 → exA2`, `exB1 → exB2`) proving by `decide`:
   $$\mathrm{peakLiveContext}([a_1, a_2, b_1, b_2]) = 1 \;<\; 2 = \mathrm{peakLiveContext}([a_1, b_1, a_2, b_2]).$$
   Serializing independent subproof chains cuts peak live working memory strictly in half while remaining in the exact same validity equivalence class!

## 3. Executable Context-Pressure-Aware Scheduler (`src/morph/passes/context_pressure_scheduling.py`)

`schedule_for_context_pressure(ir)` runs a greedy minimum-live-cut topological scheduler strictly inside each lexical scope:
1. Separates true semantic consumers (`true_succs`) from structural anchor pins (keeping `AssumeNode`s at scope entry and the terminal goal-closing node at scope exit).
2. At each step, selects among ready nodes the candidate minimizing `(born - retired, continues_active_chain, original_index)`.
3. Independently checks `_verify_admissible(candidate, original)` and enforces a strict monotonicity guard: accepts the reordered schedule iff `(peak_after, avg_after) <= (peak_before, avg_before)`.

### Empirical Ablation Measurements (`benchmarks/round4_ablation_results.json`)

| Proof DAG | Admissibility | Kernel Verified | Peak Live (Before → After) | Avg Live (Before → After) | Interpretation |
|-----------|---------------|-----------------|----------------------------|---------------------------|----------------|
| `sched_interleaved_2chains` | Preserved | PROVED | 2 → 2 | **1.400 → 1.200 (-14.3%)** | Peak hits antichain lower bound 2 (`final` consumes both `a2, b2`), avg context pressure strictly reduced |
| `sched_interleaved_3chains` | Preserved | PROVED | 3 → 3 | **2.143 → 1.714 (-20.0%)** | Peak hits antichain lower bound 3 (`final` consumes `a2, b2, c2`), avg context pressure strictly reduced |
| `MorphRepComplexity` disjoint chains (`exA, exB`) | Preserved | Lean `decide` | **2 → 1 (-50.0%)** | Strictly reduced | No multi-arity sink; peak itself drops by 50% |
