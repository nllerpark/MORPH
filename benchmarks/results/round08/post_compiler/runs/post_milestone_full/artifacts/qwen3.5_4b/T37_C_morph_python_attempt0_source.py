def T37_thm() -> Prop:
    h1 = certify(64)
    h2 = certify(225)
    h3 = have(h1 + h2 == 289, using=[h1, h2])
    h4 = certify(289)
    return h3 == h4