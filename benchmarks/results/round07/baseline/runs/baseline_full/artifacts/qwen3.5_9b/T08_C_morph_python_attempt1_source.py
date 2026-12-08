def T08_thm(a: Real, b: Real) -> Prop:
    h = have(2 * a * b <= a * a + b * b, using=[a * a - 2 * a * b + b * b >= 0])
    return h