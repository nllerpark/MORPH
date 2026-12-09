def T07_thm() -> Prop:
    h = have(forall(x, Real), implies(0 <= x * x, True))
    return h