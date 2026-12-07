def am_gm_two_vars(a: Real, b: Real) -> Prop:
    h1 = have(0 <= (a - b) ** 2)
    h2 = have((a - b) ** 2 == a ** 2 - 2 * a * b + b ** 2)
    h3 = have(0 <= a ** 2 - 2 * a * b + b ** 2, using=[h1, h2])
    h4 = have(2 * a * b <= a ** 2 + b ** 2, using=[h3])
    return h4
