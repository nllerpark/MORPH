def T04_thm(a: Real, b: Real) -> Prop:
    h1 = have((a + b)**2 + (a - b)**2 == 2*a**2 + 2*b**2, using=[assume(True)])
    with case_split() as hp:
        h2 = have(((a + b)**2 + (a - b)**2) - (2*a**2 + 2*b**2) == 0, using=[hp])
        h3 = have((a**2 + 2*a*b + b**2) + (a**2 - 2*a*b + b**2) == 2*a**2 + 2*b**2, using=[h2])
    return certify(h3)