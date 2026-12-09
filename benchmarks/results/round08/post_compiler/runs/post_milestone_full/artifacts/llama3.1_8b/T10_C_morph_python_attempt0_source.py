def T10_thm(a: Real, b: Real) -> Prop:
    h = certify(0 <= a**2 + b**2)
    return h