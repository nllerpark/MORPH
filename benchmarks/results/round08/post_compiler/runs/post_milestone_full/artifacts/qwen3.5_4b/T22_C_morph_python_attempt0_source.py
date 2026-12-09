def T22_thm() -> Prop:
    with induction(0):
        with base_case():
            h1 = have(-(-0) == 0, using=[certify(-(-0) == 0)])
            return h1
        with inductive_step() as (k, ih):
            h2 = assume(k + k == -(-k))
            h3 = have((k + k) + (k + k) == -(-(k + k)), using=[ih])
            return h3