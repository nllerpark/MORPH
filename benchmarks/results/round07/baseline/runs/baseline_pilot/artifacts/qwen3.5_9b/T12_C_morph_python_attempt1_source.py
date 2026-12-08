def T12_thm(a: Real, b: Real, c: Real) -> Prop:
    with case_split((a - b) ** 2 >= 0 and (b - c) ** 2 >= 0 and (c - a) ** 2 >= 0):
        pass
    h1 = have(a * b + b * c + c * a <= a ** 2 + b ** 2 + c ** 2, using=[h])
    return h1