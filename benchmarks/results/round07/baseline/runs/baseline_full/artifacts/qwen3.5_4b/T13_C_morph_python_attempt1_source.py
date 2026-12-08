def T13_thm(a: Real, b: Real, c: Real) -> Prop:
    h = assume(a <= b)
    h2 = assume(b <= c)
    with case_pos() as hp:
        return iff(h2, a <= c), using=[h]
    with case_neg() as hn:
        return iff(h2, a <= c), using=[h]
    return h2