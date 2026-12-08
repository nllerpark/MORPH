def T08_thm(a: Real, b: Real) -> Prop:
    h = certify(0 <= a**2)
    h = certify(0 <= b**2)
    with case_split(a == 0 or b == 0, proves=lambda: True):
        with case_pos() as hp:
            h = have(2*a*b <= a**2 + b**2, using=[hp])
        with case_neg() as hn:
            h = have(2*a*b <= a**2 + b**2, using=[hn])
    return h