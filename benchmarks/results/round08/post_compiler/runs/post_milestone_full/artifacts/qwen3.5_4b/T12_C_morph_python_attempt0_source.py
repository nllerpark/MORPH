def T12_thm(a: Real, b: Real, c: Real) -> Prop:
    h = assume(ab + bc + ca <= a**2 + b**2 + c**2)
    return h