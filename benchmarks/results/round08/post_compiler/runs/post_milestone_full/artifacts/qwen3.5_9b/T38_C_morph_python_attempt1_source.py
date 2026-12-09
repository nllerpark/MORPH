def T38_thm() -> Prop:
    h1 = have(17**2 + 144**2 == 145**2, using=[certify(17**2), certify(144**2), certify(145**2)])
    return h1