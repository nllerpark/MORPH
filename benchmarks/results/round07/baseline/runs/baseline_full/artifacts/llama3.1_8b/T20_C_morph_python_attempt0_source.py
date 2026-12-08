def T20_thm(n: Int) -> Prop:
    with induction(n):
        with base_case():
            h = certify(n < n + 1)
            return h
        with inductive_step() as (k, ih):
            h = have(k < k + 1, using=ih)
            return h