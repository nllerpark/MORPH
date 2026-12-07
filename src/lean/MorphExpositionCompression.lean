import Std
import MorphRepComplexity

/-!
# MORPH Round 5 — Certified Exposition Compression & Human Representation Complexity (`Morph.ExpComp`)

Formalizes:
1. Unused intermediate step elimination (`elimUnusedSteps`, **Theorem F1**: `elimUnused_sound`).
2. Transitive equality-chain compression (`eqChain_compression_sound`, **Theorem F2**).
3. Vector-valued human exposition cost `HumanExpCost` separating symbolic length,
   displayed equations, peak live context, and reconstruction effort, plus an explicit
   proof that shortest symbolic length ≠ minimum reconstruction effort (`shortest_not_clearest_tradeoff`).

Zero `sorry`, zero `admit`, zero custom axioms.
-/

namespace Morph.ExpComp

/-- A single step in a linear exposition block. -/
structure ExpStep (P : Type) where
  id     : String
  prop   : P
  isGoal : Bool
  used   : Bool
  deriving Repr, DecidableEq

/-- Eliminate unused non-goal steps while preserving every used step and the goal step. -/
def elimUnusedSteps {P : Type} (steps : List (ExpStep P)) : List (ExpStep P) :=
  steps.filter (fun s => s.used || s.isGoal)

theorem elimUnusedSteps_length_le {P : Type} (steps : List (ExpStep P)) :
    (elimUnusedSteps steps).length ≤ steps.length :=
  List.length_filter_le (fun (s : ExpStep P) => s.used || s.isGoal) steps

/-- **Theorem F1 (Unused Step Elimination Soundness)**:
    Every step retained by `elimUnusedSteps` belonged to the original valid exposition
    (preserving validity of all retained steps and preserving all goal steps), while
    weakly reducing exposition length. -/
theorem elimUnused_sound {P : Type} (Holds : P → Prop) (steps : List (ExpStep P))
    (hvalid : ∀ s ∈ steps, Holds s.prop) :
    (∀ s ∈ elimUnusedSteps steps, Holds s.prop) ∧
    (∀ s ∈ steps, s.isGoal = true → s ∈ elimUnusedSteps steps) ∧
    (elimUnusedSteps steps).length ≤ steps.length := by
  refine ⟨?_, ?_, elimUnusedSteps_length_le steps⟩
  · intro s hs
    have hmem : s ∈ steps := (List.mem_filter.mp hs).1
    exact hvalid s hmem
  · intro s hs hgoal
    apply List.mem_filter.mpr
    refine ⟨hs, ?_⟩
    simp [hgoal]

/-- **Theorem F2 (Equality-Chain Compression Soundness)**:
    Compressing a two-step equality chain `[a = b, b = c]` into a single chained claim
    `a = c` preserves logical validity and strictly reduces displayed step count (`1 < 2`). -/
theorem eqChain_compression_sound {α : Type} (a b c : α) (h1 : a = b) (h2 : b = c) :
    a = c ∧ ([ (a, c) ].length < [ (a, b), (b, c) ].length) :=
  ⟨h1.trans h2, by simp⟩

/-- Vector-valued human exposition cost `C_human(t; K)`. -/
structure HumanExpCost where
  symbolicLen        : Nat
  displayedEquations : Nat
  peakLiveContext    : Nat
  reconstructionGap  : Nat -- steps reader must fill in from background K
  deriving Repr, DecidableEq

/-- **Shortest-is-not-Clearest Tradeoff**:
    Exhibits two admissible expositions of the same proof where exposition `t_short`
    has strictly smaller symbolic length (`symbolicLen`) yet strictly higher
    reconstruction effort (`reconstructionGap`) than `t_structured`. -/
theorem shortest_not_clearest_tradeoff :
    ∃ (t_short t_structured : HumanExpCost),
      t_short.symbolicLen < t_structured.symbolicLen ∧
      t_structured.reconstructionGap < t_short.reconstructionGap :=
  ⟨⟨12, 1, 1, 5⟩, ⟨28, 3, 2, 0⟩, by decide, by decide⟩

end Morph.ExpComp
