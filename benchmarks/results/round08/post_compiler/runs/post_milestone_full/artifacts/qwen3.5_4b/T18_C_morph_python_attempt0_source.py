def T18_thm(a: Rat, b: Rat) -> Prop:
    h = assume(a <= b)
    with case_pos() as hp:
        h1 = have(2 * a + 1 <= 2 * b + 1, using=[h])
    return h1