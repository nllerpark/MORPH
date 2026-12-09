def T26_thm() -> Prop:
    h = assume(forall(x, Int, exists(y, Int, y == x + 1)))
    return True