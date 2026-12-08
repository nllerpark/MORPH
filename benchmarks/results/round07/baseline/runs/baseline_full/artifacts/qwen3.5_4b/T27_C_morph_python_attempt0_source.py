def T27_thm() -> Prop:
    with induction(n):
        with base_case():
            h1 = have(exists(m, Nat, m == 0), witness=0)
            h2 = certify(0 == 2 * 0)
        with inductive_step() as (k, ih):
            h3 = have(exists(m, Nat, m == 2 * k), witness=2 * k)
            h4 = ih
            h5 = have(exists(m, Nat, m == 2 * (k + 1)), witness=2 * (k + 1))
            h6 = certify(2 * (k + 1) == 2 * k + 2)
        return h4 and h5
    return forall(n, Nat, exists(m, Nat, m == 2 * n))