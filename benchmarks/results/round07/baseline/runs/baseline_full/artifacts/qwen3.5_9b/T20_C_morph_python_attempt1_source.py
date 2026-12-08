def T20_thm() -> Prop:
    h = assume(forall(n, Int, lambda n: n < n + 1))
    return h