def T16_thm(a: Rat, b: Rat, c: Rat) -> Prop:
    h_c_neq = assume(c != 0)
    return (a / c) + (b / c) == (a + b) / c