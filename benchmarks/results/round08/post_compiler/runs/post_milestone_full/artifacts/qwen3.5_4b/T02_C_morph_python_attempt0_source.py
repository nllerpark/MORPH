def T02_thm(a: Real, b: Real) -> Prop:
    h1 = have((a - b)**2 == a**2 - 2*a*b + b**2, using=[assume(True)])
    return h1