def T15_thm(a: Rat) -> Prop:
    h = assume(a != 0)
    with case_pos() as hp:
        a_val = a.numerator
        assert a_val > 0
        h1 = have((a_val / a_val == 1), using=[h])
        return h1
    with case_neg() as hn:
        a_val = -a.numerator
        assert a_val < 0
        h2 = have((-a_val / (-a_val) == 1), using=[h])
        return h2