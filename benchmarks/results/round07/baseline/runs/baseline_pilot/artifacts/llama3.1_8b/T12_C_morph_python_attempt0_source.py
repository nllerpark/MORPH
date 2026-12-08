def T12_thm(a: Real, b: Real, c: Real) -> Prop:
    h = certify(a * b + b * c + c * a <= a ** 2 + b ** 2 + c ** 2)
    with induction(3):
        with base_case():
            h = have(c * a + a * c <= a ** 2 + c ** 2, using=[h])
        with inductive_step() as (k, ih):
            h = have(a * b + b * c + c * a <= a ** 2 + b ** 2 + c ** 2, using=[ih])
    return h