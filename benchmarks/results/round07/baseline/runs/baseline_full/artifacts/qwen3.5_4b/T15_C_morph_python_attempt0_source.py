def T15_thm(a: Rat) -> Prop:
    h = assume(a != 0)
    with case_pos() as hp:
        a_p = hp.witness
        assert a_p > 0
        h1 = have((a_p / a_p == 1), using=[h])
    with case_neg() as hn:
        a_n = hn.witness
        assert a_n < 0
        h2 = have((a_n / a_n == 1), using=[h])
    return iff(h, h1 and h2)