def T25_thm() -> Prop:
    h = assume(forall(x, Int, exists(y, Int, x + y == 0)))
    return forall(x, Int, exists(y, Int, x + y == 0))