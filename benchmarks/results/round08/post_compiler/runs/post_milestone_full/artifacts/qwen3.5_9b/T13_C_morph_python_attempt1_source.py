def T13_thm(a: Real, b: Real, c: Real) -> Prop:
    h1 = assume(a <= b)
    h2 = assume(b <= c)
    with case_split(a == b):
        with case_pos() as hp_eq:
            h3 = have(a <= c, using=[hp_eq, h2])
        with case_neg() as hp_neq:
            h4 = have(a < b, using=[hp_neq, h1])
            h5 = have(b < c, using=[h4, h2]) # transitivity of < implies a < c
            h6 = have(a <= c, using=[h5])
    return h3 or h6