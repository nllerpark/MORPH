def T04_thm(a: Real, b: Real) -> Prop:
    h1 = assume((a + b)**2 == a**2 + 2*a*b + b**2)
    h2 = assume((a - b)**2 == a**2 - 2*a*b + b**2)
    h3 = have(h1, using=[h2])
    return h3