def T14_thm(a: Rat, b: Rat) -> Prop:
    h_nonzero = assume(b != 0)
    with case_pos() as hp:
        pass
    return (a / b) * b == a