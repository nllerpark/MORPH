def T22_thm() -> Prop:
    with induction(0):
        with base_case():
            h1 = have(-(-0) == 0, using=[assume(0 == 0)])
            return h1
        with inductive_step() as (k, ih):
            h2 = assume(k + 1 == k + 1)
            h3 = have(-(-(k + 1)) == k + 1, using=[ih])
            h4 = have(-(-(k + 1)) == -(-k - 1), using=[h3])
            h5 = have(-(-k - 1) == k + 1, using=[h2, certify(-(-k-1) == k+1)])
            return h5