def T34_thm(P: Prop, Q: Prop, R: Prop) -> Prop:
    h = assume((P and Q) and R)
    h1 = have(P, using=[h])
    h2 = have(Q, using=[h])
    h3 = have(R, using=[h])
    return h1 and (h2 and h3)