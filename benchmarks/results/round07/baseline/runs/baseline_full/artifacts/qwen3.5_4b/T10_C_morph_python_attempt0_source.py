def T10_thm(a: Real, b: Real) -> Prop:
    with case_pos() as hp:
        h1 = have(a >= 0, using=[hp])
        h2 = have(b >= 0, using=[hp])
        h3 = have(a**2 >= 0, using=[h1])
        h4 = have(b**2 >= 0, using=[h2])
        h5 = have(a**2 + b**2 >= 0, using=[h3, h4])
    with case_neg() as hn:
        h6 = have(a <= 0, using=[hn])
        h7 = have(b <= 0, using=[hn])
        h8 = have(-a >= 0, using=[h6])
        h9 = have(-b >= 0, using=[h7])
        h10 = have(a**2 >= 0, using=[h8])
        h11 = have(b**2 >= 0, using=[h9])
        h12 = have(a**2 + b**2 >= 0, using=[h10, h11])
    return h5