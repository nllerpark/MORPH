def T14_thm(a: Rat, b: Rat) -> Prop:
    h_nonzero = assume(b != 0)
    h_def = have(Rat(1, b) * b == 1, using=[h_nonzero])
    return (a / b) * b == a