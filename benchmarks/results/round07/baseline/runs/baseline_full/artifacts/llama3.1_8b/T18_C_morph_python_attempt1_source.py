def T18_thm(a: Rat, b: Rat) -> Prop:
    h = certify(a <= b)
    with case_split(h, proves=lambda h: (h, not h)):
        with case_pos() as hp:
            h1 = have(2 * a + 1 <= 2 * b + 1, using=[hp])
        with case_neg() as hn:
            h1 = have(2 * a + 1 <= 2 * b + 1, using=[hn])
    return implies(a <= b, 2 * a + 1 <= 2 * b + 1)