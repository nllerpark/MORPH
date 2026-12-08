def T25_thm() -> Prop:
    with induction(0) as n:
        h1 = have(exists(y, Int, 0 + y == 0), witness=0)
        h2 = assume(n + y_n == 0)
        h3 = have(exists(y, Int, (n + 1) + y == 0), witness=-(n+1))
        return exists(y, Int, n + y == 0)