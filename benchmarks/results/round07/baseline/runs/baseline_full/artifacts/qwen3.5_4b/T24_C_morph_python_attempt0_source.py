def T24_thm(a: Int, b: Int) -> Prop:
    h = assume(a <= b)
    with case_pos() as hp:
        return certify(2*a <= a + b, using=[h])
    with case_neg() as hn:
        return certify(2*a <= a + b, using=[hn])