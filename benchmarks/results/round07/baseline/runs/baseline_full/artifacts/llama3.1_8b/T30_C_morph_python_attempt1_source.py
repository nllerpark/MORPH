def T30_thm(P: Prop, Q: Prop) -> Prop:
    h = assume(P and Q)
    with case_split(P and Q, proves=[h]):
        with case_pos() as hp:
            h1 = have(Q, using=[hp])
            h2 = have(P, using=[hp])
            return implies(h1 and h2, P and Q)
        with case_neg() as hn:
            return implies(True, P and Q)
    return implies(True, P and Q)