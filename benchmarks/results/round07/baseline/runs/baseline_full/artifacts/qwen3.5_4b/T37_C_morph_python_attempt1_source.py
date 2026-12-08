def T37_thm() -> Prop:
    h1 = certify(64)
    h2 = certify(225)
    h3 = certify(289)
    return (h1 + h2 == h3)