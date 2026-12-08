def T20_thm(n: Int) -> Prop:
    h = assume(n < n + 1)
    return certify(h)