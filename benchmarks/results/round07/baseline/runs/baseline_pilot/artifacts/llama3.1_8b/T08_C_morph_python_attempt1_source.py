def T08_thm(a: Real, b: Real) -> Prop:
    h = have(0 <= a * a)
    h1 = have(0 <= b * b)
    with case_split(a * b >= 0, proves=[h, h1]):
        with case_pos() as hp:
            h2 = certify(a * b <= (a * a + b * b) / 2)
            h3 = certify((a * a + b * b) / 2 <= (a * a + b * b) / 2)
            return h2 and h3
        with case_neg() as hn:
            h4 = certify(a * b <= 0)
            h5 = certify(a * a + b * b >= 0)
            h6 = certify(a * a + b * b <= 2 * a * b)
            return h4 and h5 and h6
    return h2 and h3