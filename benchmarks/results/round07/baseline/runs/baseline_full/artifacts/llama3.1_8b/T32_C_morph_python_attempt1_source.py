def T32_thm(P: Prop, Q: Prop) -> Prop:
    with induction(P):
        with base_case() as (h,):
            h1 = have(P, using=[h])
            h2 = certify(P)
            return implies(P, or_(h2, Q))
        with inductive_step() as (k, ih):
            h1 = have(P, using=[ih])
            h2 = certify(P)
            return implies(P, or_(h2, Q))
    return implies(P, or_(P, Q))