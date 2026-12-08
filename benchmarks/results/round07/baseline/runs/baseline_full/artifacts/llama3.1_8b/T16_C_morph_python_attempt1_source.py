def T16_thm(a: Rat, b: Rat, c: Rat) -> Prop:
    h = certify(c != 0)
    with case_split(c != 0, proves=lambda: True):
        with case_pos() as hc:
            h1 = have(Rat(a * c + b * c, c * c) == Rat((a + b) * c, c * c))
            h2 = implies(h1, Rat(a * c + b * c, c * c) == Rat(a + b, c))
            return h2
        with case_neg() as hc:
            return True
    return True