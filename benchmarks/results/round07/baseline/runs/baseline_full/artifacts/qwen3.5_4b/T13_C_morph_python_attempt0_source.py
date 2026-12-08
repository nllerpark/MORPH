def T13_thm(a: Real, b: Real, c: Real) -> Prop:
    h = assume(a <= b)
    h2 = assume(b <= c)
    with case_pos() as hp:
        h3 = have(a + (b - a), using=[h])
        h4 = have((a + (b - a)) + (c - b), using=[h2, h3])
        h5 = certify(h4 == c + (a - b) + (b - a))
        h6 = certify(c + (a - b) + (b - a) == c + a)
        h7 = certify(c + a == a + c)
        h8 = certify(a + c == c + a)
        h9 = certify((c + a) + 0 == c + a)
        h10 = certify(0 + (c + a) == c + a)
        return iff(h2, h4 == c + a), using=[h]
    with case_neg() as hn:
        return iff(h2, h4 == c + a), using=[h]
    return h10