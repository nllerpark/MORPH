def T04_thm(a: Real, b: Real) -> Prop:
    with case_split(False):
        pass
    h1 = have((a + b)**2 == a**2 + 2*a*b + b**2)
    h2 = have((a - b)**2 == a**2 - 2*a*b + b**2)
    h3 = have(h1 + h2 implies ((a + b)**2 + (a - b)**2 == 2*a**2 + 2*b**2))
    return h3