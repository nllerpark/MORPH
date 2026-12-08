def T34_thm(P: Prop, Q: Prop, R: Prop) -> Prop:
    h = assume((P and Q) and R)
    with case_split(h):
        with case_pos() as hp:
            return certify((P and Q) and R implies (P and (Q and R)), using=[hp])
        with case_neg() as hn:
            return certify(False implies False)