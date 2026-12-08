def T17_thm(a: Rat, b: Rat) -> Prop:
    h_b_neq_0 = assume(b != 0)
    h_cancel = have((2 * a) / b * b == 2 * a, using=[h_b_neq_0])
    return h_cancel