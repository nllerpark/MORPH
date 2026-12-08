def T20_thm() -> Prop:
    return forall(n, Int, lambda n: n < n + 1)