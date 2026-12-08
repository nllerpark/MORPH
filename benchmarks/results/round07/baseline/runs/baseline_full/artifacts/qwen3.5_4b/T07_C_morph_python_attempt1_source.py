def T07_thm(x: Real) -> Prop:
    h1 = have(0 <= x * x, using=[])
    return certify(h1)