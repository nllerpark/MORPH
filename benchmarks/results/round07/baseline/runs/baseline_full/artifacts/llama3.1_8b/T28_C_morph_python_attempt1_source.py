def T28_thm(x: Int) -> Prop:
    y = certify(5 - x)
    return exists(y, Int, (x + y) == 5)