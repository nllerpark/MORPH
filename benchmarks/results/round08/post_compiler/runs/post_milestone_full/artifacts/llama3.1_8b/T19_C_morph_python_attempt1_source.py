def T19_thm(n: Int) -> Prop:
    with case_split(n % 2 == 0, proves=lambda _: True):
        with case_pos() as hp:
            h1 = have(2 * n + 1 != 2 * n, using=hp)
        with case_neg() as hn:
            h2 = have(2 * n + 1 != 2 * n, using=hn)
    return h1 or h2