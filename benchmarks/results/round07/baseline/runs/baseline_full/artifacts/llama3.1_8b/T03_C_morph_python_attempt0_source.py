def T03_thm(a: Real, b: Real) -> Prop:
    h = have((a + b)*(a - b) == a**2 - b**2, using=[certify((a + b)*(a - b) == a**2 + a*b - a*b - b**2)])
    h1 = have(a**2 + a*b - a*b - b**2 == a**2 - b**2, using=[h])
    return h1