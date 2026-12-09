def T04_thm(a: Real, b: Real) -> Prop:
    h = assume(a + b == a + b)
    h1 = have((a + b)**2 + (a - b)**2 == 2*a**2 + 2*b**2, using=[h])
    return h1