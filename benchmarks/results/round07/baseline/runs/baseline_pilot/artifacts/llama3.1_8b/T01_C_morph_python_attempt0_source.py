def T01_thm(a: Real, b: Real) -> Prop:
    h = have((a + b)**2 == a**2 + 2*a*b + b**2, using=[certify((a + b)**2 == a**2 + 2*a*b + b**2)])
    return h