def T19_thm(n: Int) -> Prop:
    h = assume(2*n + 1 == 2*n)
    with case_pos() as hp:
        k = n - 1
        h1 = have(k + 1 == n, using=[h])
        h2 = have(2*k + 2 + 1 == 2*k + 2, using=[h1])
        h3 = have(2*k + 3 == 2*k + 2, using=[h2])
        h4 = have(3 != 2, using=[certify(3 == 3, 2 == 2)])
    with case_neg() as hn:
        k = n - 1
        h5 = have(k + 1 == n, using=[hn])
        h6 = have(2*k + 2 + 1 == 2*k + 2, using=[h5])
        h7 = have(2*k + 3 == 2*k + 2, using=[h6])
        h8 = have(3 != 2, using=[certify(3 == 3, 2 == 2)])
    return iff(h, not(h))