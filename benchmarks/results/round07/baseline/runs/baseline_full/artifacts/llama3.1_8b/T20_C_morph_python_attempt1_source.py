def T20_thm(n: Int) -> Prop:
    with induction(n):
        with base_case():
            h = certify(n < n + 1)
            return implies(n < n + 1, True)
        with inductive_step() as (k, ih):
            h = have(k < k + 1, using=ih)
            return implies(k < k + 1, True)
    return implies(forall(n: Int, n < n + 1), True)