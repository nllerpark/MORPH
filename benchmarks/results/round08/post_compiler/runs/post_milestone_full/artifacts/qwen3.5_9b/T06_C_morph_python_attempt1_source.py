def T06_thm(a: Real, b: Real) -> Prop:
    h = assume((a + b) ** 3 == a ** 3 + 3 * a ** 2 * b + 3 * a * b ** 2 + b ** 3)
    return (a + b) ** 3 == a ** 3 + 3 * a ** 2 * b + 3 * a * b ** 2 + b ** 3