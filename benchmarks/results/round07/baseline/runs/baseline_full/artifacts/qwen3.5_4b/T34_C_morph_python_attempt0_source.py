def T34_thm(P: Prop, Q: Prop, R: Prop) -> Prop:
    def helper(p: Prop, q: Prop, r: Prop) -> Prop:
        h = assume((p and q) and r)
        with case_split(h.1 and h.2):
            with case_pos() as hp:
                h1 = have(p, using=[hp])
                h2 = have(q, using=[hp])
                h3 = have(r, using=[h])
                return certify((p and q) and r implies (p and (q and r)), using=[h1, h2, h3])
            with case_neg() as hn:
                return certify(False implies False)
    return helper(P, Q, R)