def T27_thm() -> Prop:
    with induction(n):
        with base_case():
            h1 = have(exists(m, Nat, m == 0), witness=0)
            return certify(h1)
        with inductive_step() as (k, ih):
            h2 = have(2 * k + 2 == 2 * (k + 1))
            return certify(h2)
    return forall(n, Nat, exists(m, Nat, m == 2 * n))