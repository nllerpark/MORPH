def T21_thm(a: Int, b: Int, c: Int) -> Prop:
    h = assume(a <= b)
    with case_pos() as hp:
        pass
    return a + c <= b + c