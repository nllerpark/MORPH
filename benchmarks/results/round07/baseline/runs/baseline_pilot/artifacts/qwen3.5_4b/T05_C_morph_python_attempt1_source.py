def T05_thm(a: Real, b: Real) -> Prop:
    h1 = assume((a + b)**2 == a**2 + 2*a*b + b**2)
    h2 = assume((a - b)**2 == a**2 - 2*a*b + b**2)
    h3 = have(((a + b)**2 - (a - b)**2) == (a**2 + 2*a*b + b**2 - (a**2 - 2*a*b + b**2)), using=[h1, h2])
    h4 = have((a**2 + 2*a*b + b**2 - a**2 + 2*a*b - b**2) == 4*a*b, using=[h3])
    return h4