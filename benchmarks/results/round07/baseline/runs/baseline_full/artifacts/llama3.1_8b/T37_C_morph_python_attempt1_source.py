def T37_thm() -> Prop:
    h1 = certify(8**2 + 15**2 == 289)
    h2 = certify(17**2 == 289)
    return (8**2 + 15**2 == 17**2)