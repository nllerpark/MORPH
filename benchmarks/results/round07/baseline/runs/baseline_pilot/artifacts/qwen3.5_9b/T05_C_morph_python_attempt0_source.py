def T05_thm(a: Real, b: Real) -> Prop:
    h1 = have((a + b)**2 - (a - b)**2 == 4*a*b, using=[a, b])
    return h1