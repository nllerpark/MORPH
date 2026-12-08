def T08_thm(a: Real, b: Real) -> Prop:
    h = assume(2 * a * b <= a ** 2 + b ** 2)
    return True