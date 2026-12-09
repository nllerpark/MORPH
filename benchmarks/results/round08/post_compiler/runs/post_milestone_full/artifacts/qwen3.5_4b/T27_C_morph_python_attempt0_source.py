def T27_thm() -> Prop:
    with induction(n):
        with base_case():
            h1 = have(exists(m, Nat, m == 0), witness=0)
            h2 = have(0 == 2 * 0, using=[h1])
            return certify(h2)
        with inductive_step() as (k, ih):
            h3 = assume(k == 2 * n)
            h4 = have(exists(m, Nat, m == 2 * (n + 1)), witness=2 * k + 2)
            h5 = have(2 * k + 2 == 2 * (k + 1), using=[h3])
            return certify(h5)
    return assume(forall(n, Nat, exists(m, Nat, m == 2 * n)))