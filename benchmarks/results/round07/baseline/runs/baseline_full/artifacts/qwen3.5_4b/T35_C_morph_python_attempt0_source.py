def T35_thm() -> Prop:
    h1 = certify(9)
    h2 = certify(16)
    h3 = have(h1 + h2 == 25, using=[h1, h2])
    h4 = certify(25)
    return h3 == h4