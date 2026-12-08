def T14_thm(a: Rat, b: Rat) -> Prop:
    h_b_neq_0 = assume(b != 0)
    h_def_div = have((a / b) * b == a, using=[h_b_neq_0])
    return h_def_div