def T29_thm() -> Prop:
    with induction(0):
        pass
    return forall(x, Real, exists(y, Real, x + y == 0))