/-
  MorphDAGBounds.lean — Formal Model of Pre-Render Saturating DAG Resource Bounds

  Models the postorder Lean Expr DAG pre-render saturating byte-bound pass
  implemented in `src/morph/reverse/kernel_certificate.py`.

  Scope and trust boundary:
  - Proves universally over all well-formed postorder DAGs and all byte budgets `cap : Nat`:
      1. `satTable_eq_min_exactTable`: every saturating bottom-up bound equals
         `min (cap + 1) (exactSize)`, with every intermediate value bounded by `cap + 1`.
      2. `satBound_le_cap_iff`: the linear-time saturating check `satBound ≤ cap`
         holds if and only if `exactSize ≤ cap`.
      3. `guardedRender_preserves_accepted`: whenever a sound lower bound satisfies
         `lowerBound ≤ actualBytes` and `actualBytes ≤ cap`, the pre-render guard
         accepts and returns the exact unguarded render output.
      4. `guardedRender_rejects_oversized`: whenever `lowerBound > cap`, the pre-render
         guard rejects (`none`) before invoking the renderer.
      5. Non-vacuity on the exact 22-node binary-application diamond DAG (`diamond22`):
         exact rendered size = 22,020,083 bytes (21.00 MiB), rejected at `cap = 10_000_000`
         with saturated value `10_000_001` in 22 linear steps.
  - This is a formal proof of the saturating-bound algorithm and guard contract in Lean;
    correspondence with the Python code in `kernel_certificate.py` is tested differentially
    rather than mechanically verified.
  - Zero `sorry`, zero `admit`, zero custom axioms.
-/

namespace MorphDAGBounds

/-- A node in a postorder DAG: syntax overhead bytes plus child indices. -/
structure DAGNode where
  overhead : Nat
  children : List Nat
  deriving Repr, DecidableEq

/-- Postorder acyclicity invariant: every child of node `i` has index strictly less than `i`. -/
def WellFormedPrefix (nodes : List DAGNode) : Prop :=
  ∀ i (hi : i < nodes.length), ∀ c ∈ (nodes[i]'hi).children, c < i

/-- Decidable check for postorder well-formedness. -/
def isWellFormedAux : Nat → List DAGNode → Bool
  | _, [] => true
  | idx, n :: rest => n.children.all (· < idx) && isWellFormedAux (idx + 1) rest

def isWellFormed (nodes : List DAGNode) : Bool :=
  isWellFormedAux 0 nodes

/-- Saturating addition capped at `cap + 1`. -/
def satAdd (cap a b : Nat) : Nat :=
  min (cap + 1) (a + b)

/-- Exact sum of child sizes from a previously computed table. -/
def sumExact (table : List Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => table.getD c 0 + sumExact table cs

/-- Saturating sum of child sizes capped at `cap + 1`. -/
def sumSat (cap : Nat) (table : List Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => satAdd cap (table.getD c 0) (sumSat cap table cs)

/-- Bottom-up exact size table built in postorder. -/
def exactTableAux (acc : List Nat) : List DAGNode → List Nat
  | [] => acc
  | n :: rest =>
      let v := n.overhead + sumExact acc n.children
      exactTableAux (acc ++ [v]) rest

def exactTable (nodes : List DAGNode) : List Nat :=
  exactTableAux [] nodes

/-- Bottom-up saturating size table built in postorder, capped at `cap + 1`. -/
def satTableAux (cap : Nat) (acc : List Nat) : List DAGNode → List Nat
  | [] => acc
  | n :: rest =>
      let v := satAdd cap n.overhead (sumSat cap acc n.children)
      satTableAux cap (acc ++ [v]) rest

def satTable (cap : Nat) (nodes : List DAGNode) : List Nat :=
  satTableAux cap [] nodes

/-- Guarded renderer: runs `render` only if the pre-render saturating bound is `≤ cap`. -/
def guardedRender {α : Type} (cap : Nat) (nodes : List DAGNode) (root : Nat)
    (render : Unit → Option α) : Option α :=
  if (satTable cap nodes).getD root 0 ≤ cap then render () else none

/-! ### Arithmetic lemmas for saturating addition -/

theorem satAdd_le_succ (cap a b : Nat) : satAdd cap a b ≤ cap + 1 := by
  unfold satAdd
  exact Nat.min_le_left _ _

theorem satAdd_min_left (cap a b : Nat) :
    satAdd cap (min (cap + 1) a) b = min (cap + 1) (a + b) := by
  unfold satAdd
  omega

theorem satAdd_min_right (cap a b : Nat) :
    satAdd cap a (min (cap + 1) b) = min (cap + 1) (a + b) := by
  unfold satAdd
  omega

theorem satAdd_min_both (cap a b : Nat) :
    satAdd cap (min (cap + 1) a) (min (cap + 1) b) = min (cap + 1) (a + b) := by
  unfold satAdd
  omega

/-! ### List indexing helper lemmas -/

theorem getD_append_lt {α : Type} (xs ys : List α) (d : α) (i : Nat) (hi : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_append_eq {α : Type} (xs : List α) (x d : α) :
    (xs ++ [x]).getD xs.length d = x := by
  simp [List.getD_eq_getElem?_getD]

/-! ### Main invariant: saturating table equals `min (cap + 1)` of exact table -/

theorem sumSat_eq_min_sumExact (cap : Nat) (sat exact : List Nat) (cs : List Nat)
    (h_agree : ∀ c ∈ cs, sat.getD c 0 = min (cap + 1) (exact.getD c 0)) :
    sumSat cap sat cs = min (cap + 1) (sumExact exact cs) := by
  induction cs with
  | nil =>
      simp [sumSat, sumExact]
  | cons c rest ih =>
      have hc : sat.getD c 0 = min (cap + 1) (exact.getD c 0) :=
        h_agree c (by simp)
      have hrest : ∀ k ∈ rest, sat.getD k 0 = min (cap + 1) (exact.getD k 0) :=
        fun k hk => h_agree k (by simp [hk])
      simp only [sumSat, sumExact, hc, ih hrest]
      exact satAdd_min_both cap (exact.getD c 0) (sumExact exact rest)

theorem exactTableAux_length (acc : List Nat) (nodes : List DAGNode) :
    (exactTableAux acc nodes).length = acc.length + nodes.length := by
  induction nodes generalizing acc with
  | nil => simp [exactTableAux]
  | cons n rest ih =>
      simp only [exactTableAux, ih, List.length_append, List.length_cons, List.length_nil]
      omega

theorem satTableAux_length (cap : Nat) (acc : List Nat) (nodes : List DAGNode) :
    (satTableAux cap acc nodes).length = acc.length + nodes.length := by
  induction nodes generalizing acc with
  | nil => simp [satTableAux]
  | cons n rest ih =>
      simp only [satTableAux, ih, List.length_append, List.length_cons, List.length_nil]
      omega

theorem satTableAux_eq_min_exactTableAux (cap : Nat) (satAcc exactAcc : List Nat)
    (nodes : List DAGNode)
    (hlen : satAcc.length = exactAcc.length)
    (hinv : ∀ i < exactAcc.length, satAcc.getD i 0 = min (cap + 1) (exactAcc.getD i 0))
    (hwf : isWellFormedAux exactAcc.length nodes = true) :
    ∀ i < exactAcc.length + nodes.length,
      (satTableAux cap satAcc nodes).getD i 0 =
        min (cap + 1) ((exactTableAux exactAcc nodes).getD i 0) := by
  induction nodes generalizing satAcc exactAcc with
  | nil =>
      intro i hi
      simp only [satTableAux, exactTableAux, List.length_nil, Nat.add_zero] at hi ⊢
      exact hinv i hi
  | cons n rest ih =>
      simp only [isWellFormedAux, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
      rcases hwf with ⟨hn_wf, hrest_wf⟩
      have h_agree : ∀ c ∈ n.children, satAcc.getD c 0 = min (cap + 1) (exactAcc.getD c 0) := by
        intro c hc
        exact hinv c (hn_wf c hc)
      have hsum : sumSat cap satAcc n.children = min (cap + 1) (sumExact exactAcc n.children) :=
        sumSat_eq_min_sumExact cap satAcc exactAcc n.children h_agree
      have hv : satAdd cap n.overhead (sumSat cap satAcc n.children) =
          min (cap + 1) (n.overhead + sumExact exactAcc n.children) := by
        rw [hsum]
        exact satAdd_min_right cap n.overhead (sumExact exactAcc n.children)
      let exactNext := exactAcc ++ [n.overhead + sumExact exactAcc n.children]
      let satNext := satAcc ++ [satAdd cap n.overhead (sumSat cap satAcc n.children)]
      have hlen_next : satNext.length = exactNext.length := by
        simp [satNext, exactNext, hlen]
      have hinv_next : ∀ i < exactNext.length,
          satNext.getD i 0 = min (cap + 1) (exactNext.getD i 0) := by
        intro i hi
        simp only [exactNext, List.length_append, List.length_singleton] at hi
        by_cases hlt : i < exactAcc.length
        · have hlt_sat : i < satAcc.length := by omega
          simp only [satNext, exactNext]
          rw [getD_append_lt satAcc _ 0 i hlt_sat, getD_append_lt exactAcc _ 0 i hlt]
          exact hinv i hlt
        · have heq : i = exactAcc.length := by omega
          subst heq
          simp only [satNext, exactNext]
          rw [← hlen, getD_append_eq satAcc, hlen, getD_append_eq exactAcc]
          exact hv
      have hrest_wf' : isWellFormedAux exactNext.length rest = true := by
        simpa [exactNext, List.length_append, List.length_singleton] using hrest_wf
      intro i hi
      simp only [satTableAux, exactTableAux, List.length_cons] at hi ⊢
      have hi' : i < exactNext.length + rest.length := by
        simp only [exactNext, List.length_append, List.length_singleton]
        omega
      exact ih satNext exactNext hlen_next hinv_next hrest_wf' i hi'

theorem satTable_eq_min_exactTable (cap : Nat) (nodes : List DAGNode)
    (hwf : isWellFormed nodes = true) :
    ∀ i < nodes.length,
      (satTable cap nodes).getD i 0 = min (cap + 1) ((exactTable nodes).getD i 0) := by
  intro i hi
  have h := satTableAux_eq_min_exactTableAux cap [] [] nodes rfl (by intro j hj; simp at hj) hwf i (by simpa using hi)
  exact h

theorem satBound_le_cap_iff (cap : Nat) (nodes : List DAGNode) (root : Nat)
    (hwf : isWellFormed nodes = true) (hroot : root < nodes.length) :
    (satTable cap nodes).getD root 0 ≤ cap ↔ (exactTable nodes).getD root 0 ≤ cap := by
  rw [satTable_eq_min_exactTable cap nodes hwf root hroot]
  omega

theorem satBound_bounded (cap : Nat) (nodes : List DAGNode) (root : Nat)
    (hwf : isWellFormed nodes = true) (hroot : root < nodes.length) :
    (satTable cap nodes).getD root 0 ≤ cap + 1 := by
  rw [satTable_eq_min_exactTable cap nodes hwf root hroot]
  exact Nat.min_le_left _ _

/-! ### Guarded renderer soundness and acceptance preservation -/

/-- If `exactTable` is a sound lower bound on `actualBytes` and `actualBytes ≤ cap`,
    then `guardedRender` accepts and returns the exact unguarded render result. -/
theorem guardedRender_preserves_accepted {α : Type}
    (cap : Nat) (nodes : List DAGNode) (root : Nat)
    (render : Unit → Option α) (actualBytes : Nat)
    (hwf : isWellFormed nodes = true) (hroot : root < nodes.length)
    (h_lower : (exactTable nodes).getD root 0 ≤ actualBytes)
    (h_in_budget : actualBytes ≤ cap) :
    guardedRender cap nodes root render = render () := by
  have hexact : (exactTable nodes).getD root 0 ≤ cap := Nat.le_trans h_lower h_in_budget
  have hsat : (satTable cap nodes).getD root 0 ≤ cap :=
    (satBound_le_cap_iff cap nodes root hwf hroot).mpr hexact
  unfold guardedRender
  simp only [hsat, ite_true]

/-- If the exact lower bound exceeds `cap`, `guardedRender` returns `none`
    without invoking `render`. -/
theorem guardedRender_rejects_oversized {α : Type}
    (cap : Nat) (nodes : List DAGNode) (root : Nat)
    (render : Unit → Option α)
    (hwf : isWellFormed nodes = true) (hroot : root < nodes.length)
    (h_over : cap < (exactTable nodes).getD root 0) :
    guardedRender cap nodes root render = none := by
  have hnot : ¬ ((satTable cap nodes).getD root 0 ≤ cap) := by
    intro hle
    have := (satBound_le_cap_iff cap nodes root hwf hroot).mp hle
    omega
  unfold guardedRender
  simp only [hnot, ite_false]

/-! ### Concrete non-vacuity: the 22-node binary-application diamond DAG -/

/-- Exact byte-cost model of the 22-node diamond DAG reproduced in Python:
    - node 0: `const "f"` -> `_root_.f` (8 bytes)
    - node 1: `const "a"` -> `_root_.a` (8 bytes)
    - nodes 2..21: `app(0, [i-1, i-1])` -> `(@_root_.f <left> <right>)`
      (overhead 5 bytes for `(@`, two spaces, `)` plus children `[0, i-1, i-1]`). -/
def diamond22 : List DAGNode := [
  { overhead := 8, children := [] },
  { overhead := 8, children := [] },
  { overhead := 5, children := [0, 1, 1] },
  { overhead := 5, children := [0, 2, 2] },
  { overhead := 5, children := [0, 3, 3] },
  { overhead := 5, children := [0, 4, 4] },
  { overhead := 5, children := [0, 5, 5] },
  { overhead := 5, children := [0, 6, 6] },
  { overhead := 5, children := [0, 7, 7] },
  { overhead := 5, children := [0, 8, 8] },
  { overhead := 5, children := [0, 9, 9] },
  { overhead := 5, children := [0, 10, 10] },
  { overhead := 5, children := [0, 11, 11] },
  { overhead := 5, children := [0, 12, 12] },
  { overhead := 5, children := [0, 13, 13] },
  { overhead := 5, children := [0, 14, 14] },
  { overhead := 5, children := [0, 15, 15] },
  { overhead := 5, children := [0, 16, 16] },
  { overhead := 5, children := [0, 17, 17] },
  { overhead := 5, children := [0, 18, 18] },
  { overhead := 5, children := [0, 19, 19] },
  { overhead := 5, children := [0, 20, 20] }
]

theorem diamond22_length : diamond22.length = 22 := rfl

theorem diamond22_wellFormed : isWellFormed diamond22 = true := rfl

theorem diamond22_exact_bytes : (exactTable diamond22).getD 21 0 = 22020083 := by
  decide

theorem diamond22_sat_rejected_at_10mb :
    (satTable 10000000 diamond22).getD 21 0 = 10000001 := by
  rw [satTable_eq_min_exactTable 10000000 diamond22 diamond22_wellFormed 21 (by decide)]
  rw [diamond22_exact_bytes]
  decide

theorem diamond22_guarded_rejects_at_10mb {α : Type} (render : Unit → Option α) :
    guardedRender 10000000 diamond22 21 render = none := by
  apply guardedRender_rejects_oversized 10000000 diamond22 21 render
  · exact diamond22_wellFormed
  · decide
  · rw [diamond22_exact_bytes]; omega

end MorphDAGBounds
