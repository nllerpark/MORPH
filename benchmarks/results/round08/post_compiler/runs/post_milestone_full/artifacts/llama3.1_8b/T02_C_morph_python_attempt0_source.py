def T02_thm(a: Real, b: Real) -> Prop:
    h = have((a - b) ** 2 == a ** 2 - 2 * a * b + b ** 2, using=[])
    return h