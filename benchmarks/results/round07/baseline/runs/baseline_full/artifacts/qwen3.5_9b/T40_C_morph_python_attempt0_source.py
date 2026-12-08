def T40_thm() -> Prop:
    h = assume(2**10 < 1025)
    return certify(2**10 < 1025)