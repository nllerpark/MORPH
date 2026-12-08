def T17_thm(a: Rat, b: Rat) -> Prop:
    h = assume(b != 0)
    with case_pos() as hp:
        h1 = have((2 * a / b) * b == 2 * a, using=[h])
    with case_neg() as hn:
        h2 = have((2 * a / b) * b == 2 * a, using=[h])
    return iff(h1 and h2, True)