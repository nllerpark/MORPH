def T08_thm(a: Real, b: Real) -> Prop:
    h = assume(a * a + b * b - 2 * a * b >= 0)
    return h