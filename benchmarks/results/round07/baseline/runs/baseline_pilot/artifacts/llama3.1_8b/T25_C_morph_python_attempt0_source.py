def T25_thm(x: Int) -> Prop:
    y = certify(-x == 0)
    return exists(y, Int, x + y == 0)