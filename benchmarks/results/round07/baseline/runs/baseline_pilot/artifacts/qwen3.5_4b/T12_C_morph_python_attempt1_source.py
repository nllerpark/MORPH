def T12_thm(a: Real, b: Real, c: Real) -> Prop:
    with induction(0):
        with base_case():
            h = assume(((a * b) + (b * c)) + (c * a) <= ((a ** 2) + (b ** 2)) + (c ** 2))
            return h