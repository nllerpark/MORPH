def T09_thm(a: Real, b: Real) -> Prop:
    h = certify(0 <= a * b)
    with case_split(a + b >= 0, proves=lambda: True):
        with case_pos() as hp:
            h1 = have(4 * a * b <= (a + b) ** 2, using=[h, hp])
        with case_neg() as hn:
            h1 = have(4 * a * b <= (a + b) ** 2, using=[h, hn])
    return h1