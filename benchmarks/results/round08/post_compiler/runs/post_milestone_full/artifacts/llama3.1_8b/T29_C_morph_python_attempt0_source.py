def T29_thm(x: Real) -> Prop:
    y = Real(0)
    h1 = certify(x + y == 0)
    return h1