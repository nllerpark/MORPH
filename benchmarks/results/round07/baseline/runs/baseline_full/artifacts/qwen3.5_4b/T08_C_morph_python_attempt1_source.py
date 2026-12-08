def T08_thm(a: Real, b: Real) -> Prop:
    h = assume(2*a*b <= a**2 + b**2)
    with case_pos() as hp:
        h1 = have((a - b)**2 >= 0, using=[h])
    with case_neg() as hn:
        h2 = have((a - b)**2 >= 0, using=[hn])
    return certify(2*a*b <= a**2 + b**2)