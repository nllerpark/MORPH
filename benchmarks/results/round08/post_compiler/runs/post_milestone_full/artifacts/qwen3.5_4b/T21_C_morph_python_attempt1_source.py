def T21_thm(a: Int, b: Int, c: Int) -> Prop:
    h = assume(a <= b)
    h1 = have(h + c <= b + c, using=[h])
    return h1