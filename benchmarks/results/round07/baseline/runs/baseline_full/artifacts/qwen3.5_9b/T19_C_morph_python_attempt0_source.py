def T19_thm(n: Int) -> Prop:
    h = assume(2 * n + 1 == 2 * n)
    with case_split(2 * n + 1 - 2 * n == 0):
        with case_pos() as hp:
            have(hp, implies(False))
            return False
        with case_neg() as hn:
            have(hn, implies(True))
            return True
    return False