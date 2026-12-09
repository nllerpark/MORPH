def T34_thm(P: Prop, Q: Prop, R: Prop) -> Prop:
    h = assume((P and Q) and R)
    h1 = have(P, using=[h])
    h2 = have(Q, using=[h])
    h3 = have(R, using=[h])
    h4 = have(Q and R, using=[h2, h3])
    return have(P and (Q and R), using=[h1, h4])