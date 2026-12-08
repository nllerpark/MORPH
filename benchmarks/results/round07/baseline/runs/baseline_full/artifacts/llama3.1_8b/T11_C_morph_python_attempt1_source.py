def T11_thm(a: Real, b: Real) -> Prop:
    h = certify((a + b) ** 2 <= 2 * a ** 2 + 2 * b ** 2)
    with case_split(lambda x: x <= 0, proves=lambda x: certify((a + b) ** 2 <= 2 * a ** 2 + 2 * b ** 2)):
        with case_pos() as hp:
            h1 = have((a + b) ** 2 <= 2 * a ** 2 + 2 * b ** 2, using=[hp])
            h2 = have(2 * a ** 2 + 2 * b ** 2 >= 0, using=[hp])
            h3 = have((a + b) ** 2 >= 0, using=[hp])
            h_final = certify(h1 and h2 and h3)
        with case_neg() as hn:
            h1 = have((a + b) ** 2 <= 2 * a ** 2 + 2 * b ** 2, using=[hn])
            h2 = have(2 * a ** 2 + 2 * b ** 2 >= 0, using=[hn])
            h3 = have((a + b) ** 2 >= 0, using=[hn])
            h_final = certify(h1 and h2 and h3)
    return certify(h_final)