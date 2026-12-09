def T40_thm() -> Prop:
    h1 = certify(1024 < 1025)
    h2 = certify(1024 == 2**10)
    with case_split(1024 < 1025, proves=[h1, h2]):
        with case_pos() as hp:
            h3 = certify(2**10 < 1025)
            return h3
        with case_neg() as hn:
            return False
    return False