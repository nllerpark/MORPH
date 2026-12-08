def T21_thm(a: Int, b: Int, c: Int) -> Prop:
    h = assume(a <= b)
    with case_pos() as hp:
        h1 = have(hp + c <= b + c, using=[h])
    with case_neg() as hn:
        h2 = have(hn + c <= b + c, using=[h])
    return iff(h1 and h2, a + c <= b + c)