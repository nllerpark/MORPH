def T17_thm(a: Rat, b: Rat) -> Prop:
    h_nonzero = assume(b != 0)
    h_cancel = have((2 * a) / b * b == 2 * a, using=[h_nonzero])
    return h_cancel