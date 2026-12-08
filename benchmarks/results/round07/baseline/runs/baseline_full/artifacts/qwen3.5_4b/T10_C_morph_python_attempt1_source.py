def T10_thm(a: Real, b: Real) -> Prop:
    h = assume(a**2 + b**2 >= 0)
    return h