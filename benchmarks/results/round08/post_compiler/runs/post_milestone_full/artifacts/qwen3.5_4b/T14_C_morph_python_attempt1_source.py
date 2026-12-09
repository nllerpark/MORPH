def T14_thm(a: Rat, b: Rat) -> Prop:
    h = assume(b != 0)
    h1 = have((a / b) * b == a, using=[h])
    return h1