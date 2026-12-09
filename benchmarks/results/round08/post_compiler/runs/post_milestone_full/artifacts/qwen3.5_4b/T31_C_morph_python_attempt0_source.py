def T31_thm() -> Prop:
    with case_split(and(P, Q), proves=P):
        return certify(True)