def T34_thm(P: Prop, Q: Prop, R: Prop) -> Prop:
    h1 = have((P and Q) and R)
    with case_split((P and Q) and R, proves=lambda x: x == (P and (Q and R))):
        with case_pos() as hp:
            h2 = certify(P and (Q and R))
            return h2
        with case_neg() as hn:
            return hn
    return h1