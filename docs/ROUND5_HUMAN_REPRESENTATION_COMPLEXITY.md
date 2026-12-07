# MORPH Round 5 — Human Proof Representation Complexity

**Epistemic Status**: `VERIFIED THEOREM` (`src/lean/MorphExpositionCompression.lean`) + `IMPLEMENTED ALGORITHM` (`src/morph/exposition/exposition_metrics.py`)

## 1. Vector-Valued Exposition Cost `C_human(t; K)`

Extending Round 4's vector proof cost `(mathCost, adminCost)` to human-readable expositions $t \in \mathrm{Expositions}(p, K)$, `HumanExpositionMetrics` measures a 12-component structural vector:
- `symbolic_length`, `textual_length`, `shannon_bits`
- `displayed_equations`, `derivation_steps`, `dependency_depth`, `peak_live_context`
- `unexplained_references`, `administrative_steps`, `required_background_lemmas`
- `ambiguity_count`, `reconstruction_gap` (steps the reader must reconstruct from background $K$)

## 2. Shortest Symbolic Proof ≠ Clearest Exposition (`VERIFIED THEOREM`)

**`Morph.ExpComp.shortest_not_clearest_tradeoff`** (zero `sorry`, zero axioms) formally exhibits two admissible expositions of the same proof with:
$$t_{\mathrm{short}}.\mathrm{symbolicLen} < t_{\mathrm{structured}}.\mathrm{symbolicLen} \quad\land\quad t_{\mathrm{structured}}.\mathrm{reconstructionGap} < t_{\mathrm{short}}.\mathrm{reconstructionGap}.$$
Optimizing human readability is therefore a **Pareto multi-objective problem** trading off symbolic conciseness against reader reconstruction effort — which is why MORPH exposes Levels 1–5 explicitly rather than collapsing all readers to one shortest string.

## 3. Honest Distinction: Structural Metrics vs Human Comprehension
No fabricated human participants or synthetic user studies are claimed. Structural metrics (`derivation_steps`, `peak_live_context`, `reconstruction_gap`, `PRISM sufficiency`) measure formal exposition properties. A reproducible protocol for authorized future human mathematician evaluation is specified in `docs/ROUND5_EXPERIMENTAL_RESULTS.md`.
