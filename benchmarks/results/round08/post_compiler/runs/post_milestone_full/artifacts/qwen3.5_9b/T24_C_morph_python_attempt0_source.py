def T24_thm(a: Int, b: Int) -> Prop:
    h = assume(a <= b)
    have(2 * a <= a + b, using=[h])
    return 2 * a <= a + b