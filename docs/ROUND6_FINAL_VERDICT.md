# MORPH Round 6 — Final Verdict

**Verdict**: `ROUND 6 COMPLETE — VERIFIED IMPROVEMENTS SHIPPED; ONE OBLIGATION DISCHARGED; HONEST LIMITATIONS RECORDED.`

Every claim below is backed by an actual run recorded in
`docs/ROUND6_VERIFICATION.md` (commits `f0ee844`, `cee7cc2`, plus documentation
commits). Nothing is claimed beyond what was measured.

---

## 1. What was achieved

1. **OB-R5-02 discharged**: all 10/10 true round-trip targets now reach
   `ROUND_TRIP_VERIFIED` against the actual Lean 4 kernel (was 8/10). The two
   previously open targets carry *explicit* kernel-checkable justification
   chains instead of obligations alone.
2. **Three previously undocumented trust defects found and fixed** (all
   reproduced before the fix, all covered by new tests):
   - vacuous `Therefore <goal>. QED.` exposition without any derivation
     (eliminated; honest notes + ledger obligations instead);
   - broken `field_simp; ring` tactic sequencing in the emitter
     (`field_simp <;> ring`);
   - `lean-mathlib` profile-mixing that emitted `Morph.*` names into a Mathlib
     target, producing `sorryAx`-dependent artifacts (live-environment-first
     resolution or honest `UNKNOWN_THEOREM`).
3. **One fabrication vector proven and closed**: the substring-style AM-GM
   fragment gate could attach sum-of-squares premises to non-matching goals;
   kernel-checked counterexample J3 proves this fabricates non-inferential
   derivations, and the structural gate (J1/J2-supported) prevents it.
4. **New machine-checked metatheory** where it earns its place: 3 declarations
   in `MorphJustification.lean` (17th module; 36 jobs; 0 errors/warnings;
   axioms `[propext, Classical.choice, Quot.sound]`), each mechanizing a
   property the shipped compiler now depends on.
5. **Local-model self-hosting demonstrated at pilot scale** (§8): the running
   local model (`qwen4:35b-a3b-nvfp4`, effective context 131,072 — inspected,
   not assumed) wrote valid MORPH Python and controlled discourse from spec
   alone with zero Lean training, achieving 60%/50% kernel-verified rates with
   **100% statement certification**, live integrity catches (2 statement-drift
   attempts and 2 sorry attempts detected, never counted as success), and
   **6/6 round-trip verification** of its compiled output.
6. **89/89 tests pass** (80 baseline with zero regressions + 9 new).

## 2. What was deliberately NOT done

- No abstract metatheorems added for their own sake (mission §3: actual trust
  gaps over theorem count) — J1–J3 are the only new Lean declarations.
- No LLM explanation substituted for deterministic reconstruction (§5).
- No benchmark-specific proof generation; no hardcoded solutions (§9).
- No statistical superiority claim from the N=10 pilot (§8: "small pilots
  before expanding") — the raw-verification gap between direct Lean (50%) and
  MORPH arms (60%/50%) **narrowed** versus 8B–9B models and CIs overlap; this
  is disclosed, not spin-doctored.
- No repository visibility change, no force-push, no published research
  artifacts (§12). The repository remains **private**.

## 3. Honest status of the seven-way lattice after Round 6

| Status | Where demonstrated |
|---|---|
| `KERNEL_VERIFIED` | all 10 round-trip targets + 17 pilot-verified declarations (clean axioms) |
| `SEMANTICALLY_CERTIFIED` | 6/6 arm-B and 5/5 arm-C verified theorems (100% certification of verified) |
| `DERIVATION_CERTIFIED` | 13/27 pilot extractions; 6/10 round-trip targets |
| `ROUND_TRIP_VERIFIED` | **10/10** round-trip targets; **6/6** pilot arm-B theorems |
| `PARTIAL_EXPOSITION` | honest remainder: 1 pilot extraction (opaque Iff certificate), 9/102 Round 5 metric/custom constants (OB-R5-01, unchanged) |
| `OPEN` | 2 pilot round-trip-adjacent obligations recorded (`DERIVATION_NOT_EXPRESSED_IN_DISCOURSE` for ring/omega families, OB-R6-01) |
| `UNSUPPORTED` | explicit diagnostics only (`UNKNOWN_THEOREM`, `UNRECOGNIZED_DISCOURSE`); never silently approximated |

## 4. Remaining obligations (unchanged ledger + new)

Discharged: OB-R5-02. New: OB-R6-01 (tactic-certificate families without
discourse syntax), OB-R6-02 (case-split branch structure in discourse),
OB-R6-03 (live-resolution import coverage), OB-R6-04 (lattice-shift disclosure
for Round 5 comparisons). Carried forward: OB-R3/R4/R5 ledger (parser TCB,
non-scalar certificate fragment, deep tactic inversion, human study, dependent
types, sync undecidability, …) — full table in
`docs/ROUND6_REMAINING_OBLIGATIONS.md`.

## 5. Bottom line

Round 6 converted the last two documented round-trip failures into
kernel-verified explicit-justification round-trips, closed a live fabrication
vector (proven necessary by counterexample J3), fixed a profile-mixing path that
could emit `sorryAx`-dependent artifacts, and demonstrated — at honest pilot
scale — that the running local model can both use MORPH and have its MORPH
output certified and round-tripped bidirectionally. The verification backend
remains the existing Lean kernel; MORPH remains a compilation and exposition
infrastructure, not a theorem prover, and no claim in this round exceeds the
measurements recorded above.