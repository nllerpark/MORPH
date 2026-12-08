def T32_thm(P: Prop, Q: Prop) -> Prop:
    h = assume(P)
    return have(P or Q, using=[h])