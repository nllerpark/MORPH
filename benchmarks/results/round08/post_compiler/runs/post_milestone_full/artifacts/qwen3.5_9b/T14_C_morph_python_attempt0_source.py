def T14_thm(a: Rat, b: Rat) -> Prop:
    h_nonzero = assume(b != 0)
    h_def = have(a / b * b == a, using=[h_nonzero])
    return h_def