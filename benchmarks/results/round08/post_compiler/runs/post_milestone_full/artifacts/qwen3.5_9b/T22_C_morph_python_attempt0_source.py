def T22_thm() -> Prop:
    h = assume(forall(x, Int, -(-x) == x))
    return True