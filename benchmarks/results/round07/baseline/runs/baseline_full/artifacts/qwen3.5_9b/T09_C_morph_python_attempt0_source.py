def T09_thm(a: Real, b: Real) -> Prop:
    h = assume(4 * a * b <= (a + b) ** 2)
    with case_split(a + b >= 0):
        with case_pos() as hp:
            h1 = have((a - b) ** 2 >= 0, using=[hp])
            h2 = certify(4 * a * b <= (a + b) ** 2, using=[h1])
    with case_split(a + b < 0):
        with case_neg() as hn:
            h1 = have((a - b) ** 2 >= 0, using=[hn])
            h2 = certify(4 * a * b <= (a + b) ** 2, using=[h1])
    return True