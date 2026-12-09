def T30_thm(P: Prop, Q: Prop) -> Prop:
    h = assume(P and Q)
    h1 = have(Q, using=[h])
    h2 = have(P, using=[h])
    return implies(h, h1 and h2)