def T40_thm() -> Prop:
    h = assume(2**10 == 1024)
    with case_pos() as hp:
        return have(1024 < 1025, using=[h])