def T05_thm(a: Real, b: Real) -> Prop:
    h1 = have((a + b)**2 - (a - b)**2 == 4*a*b, using=[assume((a + b)**2 == a**2 + 2*a*b + b**2), assume((a - b)**2 == a**2 - 2*a*b + b**2)])
    h2 = have(((a + b)**2 - (a - b)**2) == (a**2 + 2*a*b + b**2 - (a**2 - 2*a*b + b**2)), using=[h1])
    h3 = have((a**2 + 2*a*b + b**2 - a**2 + 2*a*b - b**2) == 4*a*b, using=[h2])
    return certify(h3)