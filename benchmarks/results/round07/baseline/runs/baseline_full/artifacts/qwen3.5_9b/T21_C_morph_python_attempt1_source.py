def T21_thm(a: Int, b: Int, c: Int) -> Prop:
    h = assume(a <= b)
    return a + c <= b + c