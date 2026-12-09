def T23_thm(a: Nat, b: Nat) -> Prop:
    h = certify(a <= b)
    with case_split(h, proves=lambda h: h):
        with case_pos() as hp:
            h1 = have(3 * a + 2 <= 3 * a + 2, using=[hp])
            h2 = have(3 * a + 2 <= 3 * b + 5, using=[h1, certify(3 * b + 5 - 3 * a - 2 >= 0)])
            return h2
        with case_neg() as hn:
            h1 = have(3 * a + 2 <= 3 * b + 5, using=[hn])
            return h1
    return h