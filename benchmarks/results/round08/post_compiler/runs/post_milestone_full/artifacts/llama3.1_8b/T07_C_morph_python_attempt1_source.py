def T07_thm(x: Real) -> Prop:
    with induction(x):
        with base_case():
            h = certify(0 <= 0)
        with inductive_step() as (k, ih):
            h = have(0 <= k, using=[ih])
            h = have(0 <= k * k, using=[h])
    return h