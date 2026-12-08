def T21_thm(a: Int, b: Int, c: Int) -> Prop:
    h = certify(a <= b)
    with case_split(a <= b, proves=lambda x: x + c <= b + c):
        with case_pos() as hp:
            h1 = have(hp, using=[h])
        with case_neg() as hn:
            h1 = have(hn, using=[h])
    return h1