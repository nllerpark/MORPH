def T28_thm(x: Int) -> Prop:
    h = assume(x + (5 - x) == 5)
    y = have(5 - x, using=[h])
    return exists(y, Int, x + y == 5, using=[h])