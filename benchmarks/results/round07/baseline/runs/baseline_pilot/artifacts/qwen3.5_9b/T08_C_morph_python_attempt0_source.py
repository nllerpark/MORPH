def T08_thm(a: Real, b: Real) -> Prop:
    h = assume(a >= 0 and b >= 0)
    with case_pos() as hp_a:
        pass
    with case_neg() as hn_a:
        pass
    return True