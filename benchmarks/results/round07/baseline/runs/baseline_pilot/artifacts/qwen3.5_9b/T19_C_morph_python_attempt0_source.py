def T19_thm(n: Int) -> Prop:
    h = assume(2 * n + 1 == 2 * n)
    with case_split(2 * n + 1 == 2 * n, proves=False):
        pass
    return False