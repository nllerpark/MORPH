def T17_thm(a: Rat, b: Rat) -> Prop:
    h = assume(b != 0)
    h1 = have((2 * a / b) * b == 2 * a, using=[h])
    return h1