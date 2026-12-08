def T05_thm(a: Real, b: Real) -> Prop:
    h = assume((a + b)**2 - (a - b)**2 == 4*a*b)
    return h