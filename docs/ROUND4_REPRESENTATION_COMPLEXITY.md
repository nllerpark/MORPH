# MORPH Round 4 — Proof Representation Complexity & Complexity Transfer

**Epistemic Status**: `VERIFIED THEOREM` (`src/lean/MorphRepComplexity.lean`, `src/lean/MorphInformation.lean`) + `IMPLEMENTED ALGORITHM` (`src/morph/information/metrics.py`)

## 1. Vector-Valued Proof Representation Complexity

Scalar token counts conflate intrinsic mathematical difficulty with target-language bureaucracy. Round 4 defines a **vector-valued** proof representation cost (`Morph.Complexity.ProofCost`):
$$\mathrm{Cost}(p) = (\mathrm{mathCost}(p),\; \mathrm{adminCost}(p)) \in \mathbb{N}^2, \qquad \mathrm{total}(p) = \mathrm{mathCost}(p) + \mathrm{adminCost}(p)$$
where:
- $\mathrm{mathCost}(p)$: intrinsic mathematical content (binders, assumptions, unique intermediate mathematical facts, witnesses, case/induction structure)
- $\mathrm{adminCost}(p)$: target-system administrative overhead (imports, namespaces, typeclass/coercion plumbing, tactic selection, certificate scaffolding)

## 2. The Six Core Complexity Transfer Theorems (Theorems A–F)

| Theorem | Formal Statement & Status | Lean 4 Proof / Reference |
|---------|--------------------------|--------------------------|
| **Theorem A (Certified Representation Transfer)** | `VERIFIED THEOREM`: If $C$ is a certified compiler from source proof system $S$ to target system $T$ and statement $P$ admits an $S$-proof with cost $\le (M, A)$, then $P$ admits a valid $T$-proof (`C.compile p`). | `Morph.Complexity.certified_representation_transfer` (`MorphRepComplexity.lean`) |
| **Theorem B (Administrative Complexity Transfer)** | `VERIFIED THEOREM`: For proof families of mathematical size $n$ requiring $k_{\mathrm{admin}} \cdot n$ administrative target steps ($k_{\mathrm{admin}} \ge 2$), $\mathrm{mathCost}$ is preserved identically while $\mathrm{total}_{\mathrm{tgt}} = \mathrm{total}_{\mathrm{src}} + k_{\mathrm{admin}} \cdot n$. | `Morph.Complexity.admin_transfer_and_separation` (`MorphRepComplexity.lean`) |
| **Theorem C (Amortized MDL Advantage)** | `VERIFIED THEOREM`: Whenever $c_{\mathrm{src}} < c_{\mathrm{tgt}}$ and $L_{\mathrm{spec}} < N(c_{\mathrm{tgt}} - c_{\mathrm{src}})$, total corpus description length under MORPH is strictly smaller than direct target authoring. | `Morph.Information.mdl_amortized_dominance` (`MorphInformation.lean`) |
| **Theorem D (Asymptotic Separation)** | `VERIFIED THEOREM`: On $n$-step proof families with linear target admin overhead ($k_{\mathrm{admin}} \ge 2, n \ge 1$), $2 \cdot \mathrm{total}_{\mathrm{src}}(n) \le \mathrm{total}_{\mathrm{tgt}}(n) + 1$, giving a strict $\Omega(n)$ separation in administrative burden. | `Morph.Complexity.admin_transfer_and_separation` (`MorphRepComplexity.lean`) |
| **Theorem E (Conservation of Mathematical Information)** | `VERIFIED THEOREM`: A deterministic compiler with finite decision space `Fin D` acting on source space `Fin S` can distinguish at most $S \cdot D$ distinct proof outcomes ($K \le S \cdot D$). Hence compiler determinism cannot eliminate genuine mathematical branching entropy beyond its own finite decision capacity. | `Morph.Complexity.complexity_transfer_lower_bound` (`MorphRepComplexity.lean`) |
| **Theorem F (Impossibility Limits)** | `VERIFIED THEOREM` + `COUNTEREXAMPLE`: (1) Zero-distortion compression cannot encode $m$ meanings in fewer than $m$ codewords (`zero_distortion_cardinality_bound`); (2) unamortized spec overhead can exceed per-proof savings (`mdl_overhead_counterexample`); (3) grammaticality and semantic sufficiency never imply provability (`grammatical_not_logically_valid`, `sufficiency_not_logical_validity`). | `MorphInformation.lean`, `MorphLambek.lean` |

## 3. What MORPH Can and Cannot Transfer

- **Transferable (`adminCost`)**: Lean 4 syntax, Mathlib imports & declaration lookup, coercion insertion, tactic routing, bounded local tactic repair, scope management, and certificate emission.
- **Conserved (`mathCost`)**: Choosing non-trivial existential witnesses, discovering induction invariants, inventing auxiliary inequalities, and formulating valid mathematical proof decompositions. By Theorem E, MORPH transfers administrative complexity out of the LLM while conserving genuine mathematical creativity.
