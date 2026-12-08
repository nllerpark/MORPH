def T03_thm(a: Real, b: Real) -> Prop:
    h = assume((a + b) * (a - b) == a**2 - b**2)
    return h