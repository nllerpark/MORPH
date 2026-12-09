def T31_thm(P: Prop, Q: Prop) -> Prop:
    h = assume(P and Q)
    return h.left