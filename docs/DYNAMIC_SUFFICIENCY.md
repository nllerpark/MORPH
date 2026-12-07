# Dynamic Sufficiency and Continuation Theorem

## Motivation

In MORPH the research process is sequential: after each action the agent
updates its **state** `S_k`.  Because the full history `H_k` quickly exceeds the
context window of a language model, we compress it to a summary `Z_k = C(S_k)`.
One‑step sufficiency (the compressed state contains enough information to pick
the optimal *immediate* action) does **not** guarantee optimality over an
entire horizon – future actions may depend on information that was discarded.

We therefore formalise a *dynamic sufficiency* condition that ensures the
compressed representation is adequate for **any** finite‑horizon decision problem.

## Formal model

* `S_k` – the full research state at step `k` (includes specifications,
  obligations, environment, etc.).
* `A_k` – the set of admissible actions at step `k`.
* `P(· | S_k, a)` – transition kernel to the next state.
* `L_k(S_k, a)` – non‑negative loss incurred by taking action `a`.
* `Z_k = C(S_k)` – deterministic compression of the state.

We consider a finite horizon `T`.  A **policy** is a sequence of mappings
`π_k : Z_k → A_k`.  The expected cumulative loss of a policy is

```
J(π) = E[ Σ_{k=0}^{T-1} L_k(S_k, π_k(Z_k)) ].
```

Let `π*` denote an optimal policy when the full state is observable, and
`π̂*` an optimal policy that only sees the compressed observations.

## Dynamic sufficiency condition

We say that the compression `C` is **dynamically sufficient** for horizon `T`
if for every admissible policy `π` that depends only on the compressed
observations there exists a policy `π'` that depends on the full state such that
`J(π) = J(π')`.  Equivalently, the optimal values coincide:

```
V_T^{full} = V_T^{compressed}
```
where `V_T^{*}` denotes the minimal achievable expected loss over horizon `T`.

## Theorem (Finite‑horizon value preservation)

*Assumptions*
1. **Markovian compression**: for all `k`, the distribution of the next
   compressed state `Z_{k+1}` depends only on `Z_k` and the chosen action, i.e.
   `P(Z_{k+1} | S_k, a) = P(Z_{k+1} | Z_k, a)`.
2. **Loss measurability**: `L_k` is a measurable function of `S_k` and `a`.
3. **Action compatibility**: the set of actions admissible given `Z_k` equals
   the projection of the actions admissible given `S_k` (no action is lost by
   compression).

*Conclusion*

Under these conditions, for any finite horizon `T` the optimal value functions
coincide:

```
V_T^{full}(s) = V_T^{compressed}(C(s))  for all states s.
```

Consequently, the optimal policy can be chosen as a function of the compressed
state without any loss of performance.

## Proof sketch

We prove the theorem by induction on the horizon `T`.

* **Base case `T = 1`**: The optimal one‑step loss is
  `min_{a∈A(s)} E[L_0(S_0, a) | S_0 = s]`.  By assumption (3) the admissible
  actions are the same when expressed in terms of `Z_0 = C(s)`.  The expectation
  depends only on the distribution of `S_0` given `Z_0`, which is exactly the
  distribution of `Z_0` (assumption 1).  Hence the minima coincide.

* **Inductive step**: Assume the claim holds for horizon `T`.  For horizon
  `T+1` we write the Bellman optimality equation for the full state:
  `V_{T+1}^{full}(s) = min_a E[ L_0(s,a) + V_T^{full}(S') ]`
  where `S'` is the next state.  By the induction hypothesis `V_T^{full}(S')`
  equals `V_T^{compressed}(C(S'))`.  Using the Markovian compression property
  (assumption 1) we can replace the expectation over `S'` with an expectation over
  `Z' = C(S')` conditioned only on `Z_0` and the chosen action.  The minimisation
  over actions can be performed on the compressed level because of assumption (3).
  This yields exactly the Bellman equation for `V_{T+1}^{compressed}`.

Thus the optimal values are equal for all horizons, establishing dynamic
 sufficiency.

## Relation to MORPH

The checkpoint files (`research/state/*.json`) are designed to satisfy the
Markovian compression property: they contain all information required to compute
the next action (environment fingerprint, outstanding obligations, etc.) and are
updated atomically after each action.  By adhering to the conditions of the
theorem we guarantee that the MORPH agent can make optimal decisions based only
on its stored checkpoint, even after context compression or model replacement.

---

## References

* R. Bellman, *Dynamic Programming*, 1957 – Bellman optimality principle.
* A. Mahajan, *State Aggregation in Markov Decision Processes*, 2010 – discusses
  sufficient statistics and lumpability.
* D. P. Bertsekas, *Dynamic Programming and Optimal Control*, Vol. 1, 2017 –
  formal treatment of value functions and policy optimality.

