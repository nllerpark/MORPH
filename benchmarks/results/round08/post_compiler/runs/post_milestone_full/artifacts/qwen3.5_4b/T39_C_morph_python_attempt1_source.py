def T39_thm() -> Prop:
    h1 = certify((3 ** 3) + (4 ** 3) + (5 ** 3) == (6 ** 3))
    return h1