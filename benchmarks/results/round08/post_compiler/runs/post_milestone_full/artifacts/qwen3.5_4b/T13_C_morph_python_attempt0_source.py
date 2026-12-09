def T13_thm(a: Real, b: Real, c: Real) -> Prop:
    h = assume(a <= b)
    h2 = assume(b <= c)
    with case_pos() as hp:
        h3 = have(hp + h2, using=[h])
    with case_neg() as hn:
        h4 = have(hn + h2, using=[h])
    return certify(a <= c, using=[h3, h4])