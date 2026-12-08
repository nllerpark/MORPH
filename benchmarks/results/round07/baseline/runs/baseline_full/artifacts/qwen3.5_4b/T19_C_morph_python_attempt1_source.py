def T19_thm(n: Int) -> Prop:
    h = assume(2*n + 1 == 2*n)
    h1 = have(3 != 2, using=[certify(3 == 3, 2 == 2)])
    return iff(h, not(h))