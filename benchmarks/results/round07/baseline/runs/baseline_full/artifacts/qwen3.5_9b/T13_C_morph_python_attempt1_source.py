def T13_thm(a: Real, b: Real, c: Real) -> Prop:
    h1 = assume(a <= b)
    h2 = assume(b <= c)
    with case_split(a == b):
        with case_pos() as hp_eq:
            h3 = have(a <= c, using=[h2, hp_eq])
        with case_neg() as hp_neq:
            h4 = have(a < b, using=[hp_neq])
            h5 = have(b < c, using=[h2, h4])
            h6 = have(a < c, using=[h4, h5])
            h7 = have(a <= c, using=[h6])
    return h3 or h7