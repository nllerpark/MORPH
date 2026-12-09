def T32_thm(P: Prop, Q: Prop) -> Prop:
    h = assume(P)
    return have(h, implies=P or Q)