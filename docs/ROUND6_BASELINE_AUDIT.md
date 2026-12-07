# MORPH Round 6 — Baseline Audit

**Epistemic Status**: `AUDIT RECEIPT` — every claim below was re-verified against the
actual repository, actual toolchain, and actual kernel during the Round 6 session
(2026-12-07). Prior-round reports were treated as claims, not facts.

---

## 1. Repository & Remote State

| Item | Observed | Verified by |
|---|---|---|
| Branch / HEAD at Round 6 start | `main` @ `6f40590` ("Consolidate MORPH Rounds 1–5") | `git log` |
| Working tree at start | clean | `git status` |
| Remote | `origin` → `https://github.com/nllerpark/MORPH.git` | `git remote -v` |
| Repository visibility | **PRIVATE** | `gh repo view nllerpark/MORPH --json visibility` |
| `origin/main` vs local `main` | identical (`6f40590`), pushed `2026-12-07T07:31:42Z` | `git log origin/main`, `gh repo view pushedAt` |

**Conclusion**: the Round 5 consolidation **and** the private GitHub update were
completed before Round 6 began. No force-push or visibility change was performed at
any point in Round 6.

## 2. Toolchain & Environment (measured, not assumed)

| Component | Observed |
|---|---|
| Python | 3.15.2 (README documents 3.14.2 as the tested version — newer patch line, all 80 baseline tests pass unchanged) |
| Lean 4 / Lake | 4.36.0 / 5.0.0 (`leanprover--lean4---v4.36.0`) |
| Prebuilt Mathlib workspace | present at `/Users/ada/opt/finer/lean` (discovered automatically; zero downloads/rebuilds) |
| Ollama server | reachable at `127.0.0.1:11434`; resident model `qwen4:35b-a3b-nvfp4` (mlx runner) |
| **Effective context length** | **131,072 tokens** (inspected via `/api/ps`) — *not* the reported one-million-token window; Round 6 experiments use conservative budgets |
| astop daemon | healthy (`astop 0.7.0-rc.5`, `GET /v1/health` → `status: ok`) |

## 3. Baseline Verification Runs (before any Round 6 change)

- **Test suite**: `python3 -m unittest discover -s tests` → **80/80 OK** (110.5 s).
- **Lean metatheory build**: `.lake/build/lib/lean` contained all 16 modules' olean
  artifacts; incremental `lake build Morphed` clean.
- **OB-R5-02 reproduction** (the two documented round-trip failures):
  - `elem_07_am_gm_2` → `EXPOSITION_SEMANTICALLY_CERTIFIED`, roundtrip `OPEN`.
    Generated controlled discourse contained the **vacuous** closing
    `Therefore <goal>. QED.` with **zero justification steps** — the
    `nlinarith [sq_nonneg (a - b)]` certificate was short-circuited by the opaque
    wrapper lemma `le_of_not_gt` (`exact_hit=True` suppressed family reconstruction).
  - `elem_11_rat_div_cancel` → `EXPOSITION_SEMANTICALLY_CERTIFIED`, roundtrip `OPEN`.
    Its discourse *did* carry a `Since hb, h_final:` step, but the forward emitter's
    `field_simp; ring` sequence is **broken**: `field_simp` already closes
    `(a / b) * b = a`, so `; ring` fails with "No goals to be solved" (reproduced
    directly in the Mathlib workspace).
- **Profile-mixing defect discovered during the audit** (not previously documented):
  under `lean-mathlib`, `TheoremRegistry.resolve` returned static `MorphRuntime`
  names (e.g. `Morph.sq_nonneg`) that **do not exist in the Mathlib workspace**
  target environment. A generated file citing them elaborates to a declaration
  depending on `sorryAx` (Lean error recovery). The forbidden-axiom audit caught
  this and reported `OPEN` — the trust model held — but the emitted artifact was
  broken. Reproduced with a direct `lake env lean` run in the Mathlib workspace:
  `'MorphGenerated.am_gm_rt' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]`.
- **Grammar parity gap**: the forward discourse frontend accepts
  `Have <h>: <prop>.` but the Lambek+DRT rich re-parser grammar has **no `Have`
  marker**, so a `Have` line would fail re-parse verification (`LAMBEK_PARSE_ERROR`).

## 4. Source & Documentation Inventory

- 16 Lean metatheory modules (`src/lean/`), 47 Python modules under `src/morph/`,
  8 test files, 60+ `docs/ROUND{1,4,5}_*.md` reports, `benchmarks/` raw JSON results
  for Rounds 2–5 — all present and consistent with `PROOF_LEDGER.md` and
  `PROGRESS.md`.
- `OPEN_OBLIGATIONS.md` ledger (16 obligations OB-R3-*/OB-R4-*/OB-R5-*) matches the
  Round 5 reports; no obligation was found to be silently discharged.

## 5. Audit Verdict

The Round 5 state is **genuine and reproducible**: tests pass, builds are clean,
remote is private and synchronized, and the two documented OB-R5-02 failures
reproduce exactly. The audit additionally surfaced **three previously undocumented
defects** (vacuous-QED exposition, broken `field_simp; ring` sequencing, and the
`lean-mathlib` profile-mixing `sorryAx` artifact path), all addressed in Round 6
M1/M2 (see `ROUND6_COMPILER_IMPROVEMENTS.md` and `ROUND6_VERIFICATION.md`).

*No user changes were present or altered; no force-push; no visibility change.*