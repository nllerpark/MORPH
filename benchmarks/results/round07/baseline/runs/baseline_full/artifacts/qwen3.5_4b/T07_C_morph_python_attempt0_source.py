def T07_thm(x: Real) -> Prop:
    with case_pos() as hp:
        h1 = have(0 <= x, using=[hp])
        h2 = have(x * x >= 0, using=[h1])
        return certify(h2)
    with case_neg() as hn:
        return certify(False)