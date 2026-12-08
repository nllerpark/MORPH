def T28_thm(x: Int) -> Prop:
    def witness() -> Int:
        return 5 - x
    h = assume(x + (5 - x) == 5)
    y = have(witness())
    return exists(y, Int, x + y == 5, using=[h])