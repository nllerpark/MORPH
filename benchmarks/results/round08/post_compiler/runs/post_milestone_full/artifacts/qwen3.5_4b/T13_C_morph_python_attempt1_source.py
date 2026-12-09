def T13_thm(a: Real, b: Real, c: Real) -> Prop:
    h = assume(a <= b)
    h2 = assume(b <= c)
    return have(h + h2, using=[h])