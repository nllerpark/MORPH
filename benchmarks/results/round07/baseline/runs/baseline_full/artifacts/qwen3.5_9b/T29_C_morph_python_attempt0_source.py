def T29_thm() -> Prop:
    with forall(x, Real, P):
        return exists(y, Real, x + y == 0)