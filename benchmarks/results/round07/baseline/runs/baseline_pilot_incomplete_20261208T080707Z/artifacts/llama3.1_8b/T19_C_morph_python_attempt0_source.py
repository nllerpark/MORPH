def T19_thm(n: Int) -> Prop:
    h = certify(2 * n + 1 != 2 * n)
    return h