def T16_thm(a: Rat, b: Rat, c: Rat) -> Prop:
    h_c_neq = assume(c != 0)
    h_num = have((a / c) + (b / c) == (a + b) / c, using=[h_c_neq])
    return h_num