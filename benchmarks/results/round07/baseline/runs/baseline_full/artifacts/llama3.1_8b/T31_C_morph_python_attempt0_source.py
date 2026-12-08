def T31_thm(P: Prop, Q: Prop) -> Prop:
    h = have(P and Q)
    with case_split(lambda x: x, proves=lambda x: x):
        with case_pos() as hp:
            h1 = certify(hp)
            h2 = certify(hp)
            return h2
        with case_neg() as hn:
            return Prop()
    return Prop()