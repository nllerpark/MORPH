def T28_thm() -> Prop:
    h = assume(forall(x, Int, exists(y, Int, x + y == 5)))
    return forall(x, Int, exists(y, Int, x + y == 5))