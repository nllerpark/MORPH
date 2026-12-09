def T04_thm(a: Real, b: Real) -> Prop:
    h = have((a + b) ** 2 == a ** 2 + 2 * a * b + b ** 2)
    h1 = have((a - b) ** 2 == a ** 2 - 2 * a * b + b ** 2)
    with case_split((a + b) ** 2 + (a - b) ** 2 == a ** 2 + 2 * a * b + b ** 2 + a ** 2 - 2 * a * b + b ** 2, proves=True):
        with case_pos() as hp:
            h2 = certify(2 * a ** 2 + 2 * b ** 2 == a ** 2 + 2 * a * b + b ** 2 + a ** 2 - 2 * a * b + b ** 2)
            return implies(h2, (a + b) ** 2 + (a - b) ** 2 == 2 * a ** 2 + 2 * b ** 2)
        with case_neg() as hn:
            return hn
    return implies(h, (a + b) ** 2 + (a - b) ** 2 == 2 * a ** 2 + 2 * b ** 2)