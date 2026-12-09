def T22_thm() -> Prop:
    def T22(x: Int) -> Prop:
        return -(-x) == x
    return forall(x: Int, T22(x))