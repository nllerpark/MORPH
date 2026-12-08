def T30_thm(P: Prop, Q: Prop) -> Prop:
    h = assume(P and Q)
    have(Q, using=[h])
    have(h1, P, using=[h])
    return Q and P