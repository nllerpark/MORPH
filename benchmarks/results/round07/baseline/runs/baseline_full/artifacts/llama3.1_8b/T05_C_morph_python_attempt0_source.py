def T05_thm(a: Real, b: Real) -> Prop:
    h = have((a + b)**2 - (a - b)**2 == 4*a*b, using=[certify((a + b)**2 - (a - b)**2 == (a + b + a - b)*(a + b - a + b))])
    h1 = have(4*a*b == 4*a*b, using=[certify(4*a*b == 4*a*b)])
    with case_split((a + b)**2 - (a - b)**2 == 4*a*b, proves=[h, h1]):
        with case_pos() as hp:
            h2 = have((a + b)**2 - (a - b)**2 == 4*a*b, using=[hp])
            return h2
        with case_neg() as hn:
            h3 = have((a + b)**2 - (a - b)**2 != 4*a*b, using=[hn])
            return h3
    return have((a + b)**2 - (a - b)**2 == 4*a*b)