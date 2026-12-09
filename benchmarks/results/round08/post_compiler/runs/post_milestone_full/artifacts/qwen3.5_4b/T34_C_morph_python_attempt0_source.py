def T34_thm(P: Prop, Q: Prop, R: Prop) -> Prop:
    def h1() -> Prop:
        return assume((P and Q) and R)
    def h2() -> Prop:
        return have(P, using=[h1])
    def h3() -> Prop:
        return have(Q, using=[h1])
    def h4() -> Prop:
        return have(R, using=[h1])
    def h5() -> Prop:
        return have(Q and R, using=[h3, h4])
    def h6() -> Prop:
        return have(P and (Q and R), using=[h2, h5])
    return certify(h6)