def T26_thm(x: Int) -> Prop:
    h = certify(x + 1 == x + 1)
    with case_split(x < 0, proves=lambda: certify(True)):
        with case_split(x == 0, proves=lambda: certify(True)):
            with case_split(x > 0, proves=lambda: certify(True)):
                pass
    h1 = have(exists(y, Int, y == x + 1), witness=x + 1)
    return h1