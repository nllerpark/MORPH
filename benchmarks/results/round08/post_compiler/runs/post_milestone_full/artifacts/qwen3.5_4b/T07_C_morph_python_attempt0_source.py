def T07_thm(x: Real) -> Prop:
    with induction(0):
        with base_case():
            h1 = have(x == 0, using=[assume(x == 0)])
            h2 = certify(0 <= 0**2)
            return and(h1, h2)
        with inductive_step() as (k, ih):
            h3 = assume(k >= 0)
            h4 = have(k**2 >= 0, using=[ih])
            h5 = certify((k + 1)**2 >= 0)
            return and(h4, h5)
    return forall(x: Real, 0 <= x**2)