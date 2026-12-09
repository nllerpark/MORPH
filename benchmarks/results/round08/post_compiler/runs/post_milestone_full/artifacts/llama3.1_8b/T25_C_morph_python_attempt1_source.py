def T25_thm(x: Int) -> Prop:
    with case_split(x == 0, proves=lambda _: True):
        with case_pos() as hp:
            y = certify(-x == 0)
            return exists(y, Int, x + y == 0)
        with case_neg() as hn:
            return exists(-x, Int, x + (-x) == 0)