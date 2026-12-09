def T10_thm(a: Real, b: Real) -> Prop:
    with induction(2):
        with base_case():
            h = certify(0 <= a**2 + b**2)
        with inductive_step() as (k, ih):
            h = certify(0 <= (a**2 + b**2) + k**2)
    return h