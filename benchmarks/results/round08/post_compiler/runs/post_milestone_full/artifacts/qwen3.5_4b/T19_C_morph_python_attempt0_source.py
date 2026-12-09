def T19_thm(n: Int) -> Prop:
    h = assume(2*n + 1 == 2*n)
    with case_pos() as hp:
        pass
    with case_neg() as hn:
        pass
    return not(h)