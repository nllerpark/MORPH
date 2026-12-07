# Contributing to MORPH

MORPH is a private mathematical research repository. Contributions must adhere strictly to MORPH's soundness, epistemic honesty, and reproducibility standards.

## Mandatory Soundness Policy
The following are strictly forbidden in any code, proof, or benchmark:
- `sorry`, `admit`, `sorryAx`, or unauthorized custom Lean axioms.
- Hidden assumptions, theorem weakening, theorem substitution, or fabricated proof steps/dependencies.
- Circular correctness definitions (e.g., defining semantic equivalence as successful compilation).
- Benchmark-specific hardcoded translation or decompilation scripts.
- Hidden LLM dependencies inside deterministic compiler or reverse-compiler paths.

## Required Verification Before Committing
1. Build all Lean 4 metatheory modules cleanly:
   ```bash
   lake build Morphed
   ```
2. Run the full regression and adversarial test suite:
   ```bash
   python3 -m unittest discover -s tests -p 'test_*.py' -v
   ```
3. Audit new Lean declarations with `#print axioms` to confirm only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) or none.
4. Clearly label epistemic status in documentation (`KERNEL-VERIFIED THEOREM`, `ABSTRACT METATHEORETICAL GUARANTEE`, `EXECUTABLE IMPLEMENTATION GUARANTEE`, `EXPERIMENTALLY VERIFIED BEHAVIOR`, `CONDITIONAL RESULT`, `OPEN OBLIGATION`).
5. Never commit credentials, local caches (`.lake/`, `.morph_cache/`, `__pycache__/`), or unrelated private repositories.
