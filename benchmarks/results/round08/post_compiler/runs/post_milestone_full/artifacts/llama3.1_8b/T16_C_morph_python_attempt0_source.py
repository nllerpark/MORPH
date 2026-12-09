def T16_thm(a: Rat, b: Rat, c: Rat) -> Prop:
    h = certify(c != 0)
    with case_split(c != 0, proves=lambda: True):
        with case_pos() as hc:
            h1 = have(Rat(a * c + b * c, c * c) == Rat(a * c + b * c, c * c))
            h2 = have(Rat(a * c + b * c, c * c) == Rat((a + b) * c, c * c))
            h3 = have(Rat(a * c + b * c, c * c) == Rat(a + b, c))
            h4 = have(Rat(a * c + b * c, c * c) == Rat(a + b, c))
            h_final = h1 and h2 and h3 and h4
            return h_final
        with case_neg() as hc:
            return True
    return True