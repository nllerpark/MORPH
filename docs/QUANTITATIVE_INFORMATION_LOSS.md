# Quantitative Information‑Loss Theorem

## Setting

We consider a *research process* modelled as a partially observable Markov
decision process (POMDP).  The full research history is a random variable `H`
while the agent only retains a *compressed* representation `Z = C(H)`.  At each
step the agent chooses an action `a ∈ A` incurring a non‑negative loss
`L(S, a) ∈ [0, L_max]`.  The optimal expected loss when the full history is
available is

```
R_full =  inf_{π}  E[ L(S, π(S)) ]
```

where `π` ranges over policies that may depend on the entire state `S`.  When the
agent is restricted to the compressed observation `Z`, the optimal expected loss
is

```
R_compressed = inf_{π'} E[ L(S, π'(Z)) ]
```

The **information‑loss gap** is `Δ_R = R_compressed - R_full`.

## Theorem (Upper bound via mutual information)

Assume:

1. The loss is bounded: `0 ≤ L(S, a) ≤ L_max` for all states and actions.
2. The policy class is unrestricted (any measurable function of the
   observation is allowed).
3. The joint distribution of `(S, H)` is well‑defined and the compression
   function `C` is deterministic.

Then the following inequality holds:

```
Δ_R ≤ L_max · E[ TV( P(S|H) , P(S|Z) ) ]
```

where `TV` denotes the total‑variation distance between the conditional
distributions of the state given the full history versus the compressed
observation.

Moreover, using Pinsker’s inequality we obtain the information‑theoretic bound:

```
Δ_R ≤ L_max · sqrt( I(S;H | Z) / 2 )
```

with `I(S;H | Z)` the conditional mutual information.

## Proof sketch

* Start from the definition of `R_compressed` and note that any policy based on
  `Z` can be simulated by a policy that first samples a full history `H`
  conditioned on `Z` and then applies the optimal full‑history policy.
* The expected loss difference reduces to the expected difference of the loss
  under two distributions over states: the true posterior `P(S|H)` and the
  approximated posterior `P(S|Z)`.
* By the boundedness of the loss, the loss difference is at most `L_max` times
  the total‑variation distance between the two distributions (standard coupling
  argument).
* Apply Pinsker’s inequality to replace total variation by mutual information.

The result shows that *information loss* (measured by `TV` or `I`) directly
controls the degradation in decision quality.  In the MORPH setting the
compression `C` corresponds to the context‑window truncation performed by a
large language model; the theorem quantifies how much optimality can be lost
when the model no longer sees the full research history.

---

## Implications for MORPH

* The checkpoint files (`research/state/*.json`) constitute a **sufficient
  statistic** `Z` if they preserve the relevant parts of `H` that affect the
  next action (environment fingerprint, outstanding obligations, etc.).
* By ensuring that `C` discards only information that does not influence the
  optimal action, we keep `TV` (and thus `Δ_R`) close to zero.
* The theorem provides a quantitative target: design `C` such that the mutual
  information term is below a chosen threshold, guaranteeing that the additional
  expected loss stays within a budget.

---

## References

* C. Shannon, *A Mathematical Theory of Communication*, 1948 – defines mutual
  information.
* D. MacKay, *Information Theory, Inference, and Learning Algorithms*, 2003 –
  presents Pinsker’s inequality.
* G. Bertsekas & S. Shreve, *Stochastic Optimal Control*, 1996 – discusses
  decision‑theoretic formulations similar to `R_full` and `R_compressed`.

