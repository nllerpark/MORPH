def T07_thm() -> Prop:
    with forall(x, Real) as hx:
        h = have(0 <= x * x)
        return h