def T04_thm(a: Real, b: Real) -> Prop:
    h1 = have((a + b)**2 + (a - b)**2 == 2*a**2 + 2*b**2, using=[a, b])
    return h1