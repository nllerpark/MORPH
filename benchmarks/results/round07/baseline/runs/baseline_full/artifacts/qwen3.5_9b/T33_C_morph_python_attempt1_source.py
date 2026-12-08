def T33_thm(P, Q, R: Prop) -> Prop:
    h1 = assume(P implies Q)
    h2 = assume(Q implies R)
    h3 = assume(P)
    h4 = have(Q, using=[h1, h3])
    h5 = have(R, using=[h2, h4])
    return P implies (Q implies R) implies (P implies R)