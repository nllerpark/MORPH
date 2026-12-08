def T15_thm(a: Rat) -> Prop:
    h = certify(a != 0)
    with case_split(a == 0, proves=lambda P: P):
        with case_pos() as ha:
            h1 = have(a / a == 1)
            return h1
        with case_neg() as ha:
            return certify(False)
    return certify(True)