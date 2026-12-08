def T09_thm(a: Real, b: Real) -> Prop:
    h = assume((4 * a) * b <= (a + b) ** 2)
    with case_split((a - b) ** 2 >= 0):
        with case_pos() as hp:
            h1 = have(4 * a * b <= (a + b) ** 2, using=[hp])
            return h1
    with case_neg() as hn:
        return False