def T16_thm(a: Rat, b: Rat, c: Rat) -> Prop:
    h = assume(c != 0)
    with case_split(c == 0):
        with case_pos() as hp:
            return have(iff((a/c + b/c) == (a+b)/c), using=[h])
        with case_neg() as hn:
            return have(exists(y, Rat, y == a/c + b/c), witness=a/c + b/c)
    return certify((a/c + b/c) == (a+b)/c)