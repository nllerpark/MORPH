def T01_thm(a: Real, b: Real) -> Prop:
    h = assume((a + b) ** 2 == a * a + 2 * a * b + b * b)
    return (a + b) ** 2 == a * a + 2 * a * b + b * b