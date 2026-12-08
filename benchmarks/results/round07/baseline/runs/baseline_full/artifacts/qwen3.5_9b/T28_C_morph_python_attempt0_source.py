def T28_thm() -> Prop:
    h = assume(forall(x, Int, x + y == 5))
    return exists(y, Int, forall(x, Int, x + y == 5))