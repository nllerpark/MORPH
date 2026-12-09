def T03_thm(a: Real, b: Real) -> Prop:
    h1 = assume((a + b) * (a - b) == a**2 - b**2)
    return h1