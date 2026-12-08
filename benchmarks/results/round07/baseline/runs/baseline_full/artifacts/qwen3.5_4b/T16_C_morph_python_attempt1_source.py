def T16_thm(a: Rat, b: Rat, c: Rat) -> Prop:
    h = assume(c != 0)
    with case_split(c == 0):
        with case_pos() as hp:
            return have((a/c + b/c) == (a+b)/c)
        with case_neg() as hn:
            return have((a/c + b/c) == (a+b)/c)
    return have((a/c + b/c) == (a+b)/c)