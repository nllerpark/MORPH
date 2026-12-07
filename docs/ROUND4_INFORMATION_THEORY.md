# MORPH Round 4 — Information-Theoretic Foundations of Proof Compilation

**Epistemic Status**: `VERIFIED THEOREM` (`src/lean/MorphInformation.lean`) + `CONDITIONAL THEOREM` (Shannon/Pinsker bounds) + `IMPLEMENTED ALGORITHM` (`src/morph/information/metrics.py`)

## 1. Semantic Sufficiency & Decision Preservation

Let $X$ denote a surface mathematical proof representation, $Z = \pi(X)$ its typed MORPH Proof IR, $C$ the mathematical context, and $M = \mathrm{sem}(X)$ its formal mathematical meaning (statement + proof validity).

- **`DEFINITION` (Exact Semantic Sufficiency)**: $Z$ is semantically sufficient for $M$ given $C$ iff $I(M; X \mid Z, C) = 0$.
- **`VERIFIED THEOREM` (`Morph.Information.det_preservation_implies_zero_risk_loss`)**: For any finite distribution $w$, decision rule $\delta$, and deterministic lossless semantic encoder/decoder satisfying `DetSemPreserving sem enc dec` ($\mathrm{dec}(\mathrm{enc}(x)) = \mathrm{sem}(x)$), the expected Bayes risk on the encoded representation equals the original expected risk with **zero loss**:
  $$\mathbb{E}[\ell(\mathrm{sem}(x), \delta(\mathrm{dec}(\mathrm{enc}(x))))] = \mathbb{E}[\ell(\mathrm{sem}(x), \delta(\mathrm{sem}(x)))].$$
- **`COUNTEREXAMPLE` (`Morph.Information.sufficiency_not_logical_validity`)**: A representation $Z$ can satisfy `DetSemPreserving` (exact sufficiency, zero risk loss, $I(M; X \mid Z) = 0$) for the proposition $M = \mathrm{False}$ while `¬ Valid M` holds. Semantic sufficiency guarantees faithful encoding of *meaning*, NEVER logical *provability*!

## 2. Zero-Distortion Semantic Compression Lower Bound

**`VERIFIED THEOREM` (`Morph.Information.zero_distortion_cardinality_bound`)**:
If $\mathrm{sem} : X \to \mathrm{Fin}\, m$ is surjective (there are $m$ distinct mathematical meanings) and $(\mathrm{enc}, \mathrm{dec})$ is a zero-distortion semantic code into $\mathrm{Fin}\, k$, then
$$m \le k \quad\Longleftrightarrow\quad \lceil \log_2 k \rceil \ge \lceil \log_2 m \rceil.$$
Proved constructively from `Morph.Information.fin_pigeonhole` with zero `sorry` and zero custom axioms. In the probabilistic setting (`CONDITIONAL THEOREM`), by Shannon's source coding theorem, the expected zero-distortion codeword length satisfies $\mathbb{E}[L(Z)] \ge H(M \mid C)$.

## 3. Minimum Description Length (MDL) & Amortized Proof Cost

For a corpus of $N$ proofs compiled against a shared specification/grammar of description length $L_{\mathrm{spec}}$:
$$L_{\mathrm{total}}(N) = L_{\mathrm{spec}} + \sum_{i=1}^{N} L(p_i \mid \mathrm{spec}).$$

- **`VERIFIED THEOREM` (`Morph.Information.mdl_amortized_dominance`)**: If per-proof encoding cost is strictly smaller under MORPH ($c_{\mathrm{src}} < c_{\mathrm{tgt}}$), then for every corpus size $N$ with $L_{\mathrm{spec}} < N \cdot (c_{\mathrm{tgt}} - c_{\mathrm{src}})$ (i.e., $N > N^* = \lceil L_{\mathrm{spec}} / (c_{\mathrm{tgt}} - c_{\mathrm{src}}) \rceil$), MORPH achieves strictly lower total description length:
  $$L_{\mathrm{spec}} + N \cdot c_{\mathrm{src}} < N \cdot c_{\mathrm{tgt}}.$$
- **`COUNTEREXAMPLE` (`Morph.Information.mdl_overhead_counterexample`)**: Conversely, when $L_{\mathrm{spec}}$ is NOT amortized (e.g., Round 3 re-sending the 699-token `MORPH_SOURCE_SPEC.md` uncached on every prompt, $N_{\mathrm{eff}} = 1$), the fixed prompt overhead can exceed the per-proof savings: $L_{\mathrm{spec}} + 1 \cdot c_{\mathrm{src}} > 1 \cdot c_{\mathrm{tgt}}$. This directly explains Round 3's input-token overhead and motivated Round 4's 70.24%-compressed `COMPACT_MORPH_SPEC` (208 est. tokens).
