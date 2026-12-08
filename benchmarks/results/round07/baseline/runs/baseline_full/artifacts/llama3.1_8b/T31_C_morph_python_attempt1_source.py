def T31_thm(P: Prop, Q: Prop) -> Prop:
    h = have(P and Q)
    with case_split(lambda x: x, proves=lambda x: x):
        with case_pos() as hp:
            h1 = certify(hp)
            return implies(h1, P)
        with case_neg() as hn:
            return implies(False, P)
    return implies(False, P)