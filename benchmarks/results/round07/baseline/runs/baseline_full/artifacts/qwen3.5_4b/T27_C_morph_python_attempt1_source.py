def T27_thm() -> Prop:
    with induction(n):
        with base_case():
            h1 = have(exists(m, Nat, m == 0), witness=0)
            h2 = certify(0 == 2 * 0)
        with inductive_step() as (k, ih):
            h3 = ih
            h4 = have(exists(m, Nat, m == 2 * (k + 1)), witness=2 * (k + 1))
            h5 = certify(2 * (k + 1) == 2 * k + 2)
        return h3 and h4
    return forall(n, Nat, exists(m, Nat, m == 2 * n))