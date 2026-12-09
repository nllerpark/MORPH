def T40_thm() -> Prop:
    h = assume(2**10 == 1024)
    return have(1024 < 1025, using=[h])