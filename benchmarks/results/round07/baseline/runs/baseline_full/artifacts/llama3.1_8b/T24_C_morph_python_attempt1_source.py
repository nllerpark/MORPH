def T24_thm(a: Int, b: Int) -> Prop:
    h = certify(a <= b)
    with case_split(h, proves=[h1 := have(2*a <= a + b, using=[h])]):
        with case_pos() as hp:
            h2 = certify(2*a <= a + b)
            return implies(True, h2)
        with case_neg() as hn:
            return False
    return True