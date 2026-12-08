def T13_thm(a: Real, b: Real, c: Real) -> Prop:
    with induction(3):
        with base_case():
            h = certify(a <= b)
        with inductive_step() as (k, ih):
            h1 = have(b <= c, using=[ih])
            h2 = have(a <= c, implies(b <= c))
            h_final = and(h1, h2)
    return h_final