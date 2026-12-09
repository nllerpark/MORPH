def T17_thm(a: Rat, b: Rat) -> Prop:
    h = certify(a * b == b * a)
    h1 = have(exists(y, Rat, a * y == y * a), witness=b)
    with case_split(h1, proves=lambda x: x == 1):
        with case_pos() as hp:
            h2 = certify(b != 0)
            h3 = have(2 * a * b == 2 * a * b, using=[h2])
            return h3
        with case_neg() as hn:
            return False
    return False