def T31_thm() -> Prop:
    h = assume(and(P, Q))
    return have(P, using=[h])