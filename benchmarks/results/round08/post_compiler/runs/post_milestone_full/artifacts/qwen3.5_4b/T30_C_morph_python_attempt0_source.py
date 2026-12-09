def T30_thm() -> Prop:
    h = assume(forall(P,Prop,Q,(P and Q)))
    with case_split(Q):
        with case_pos() as hp:
            return have((Q and P), using=[h])
        with case_neg() as hn:
            return have((Q and P), using=[h])
    return certify(True)