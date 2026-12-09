def T07_thm(x: Real) -> Prop:
    h = certify(0 <= x * x)
    return h