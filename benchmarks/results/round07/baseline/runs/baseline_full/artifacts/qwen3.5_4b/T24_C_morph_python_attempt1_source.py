def T24_thm(a: Int, b: Int) -> Prop:
    h = assume(a <= b)
    return certify(2*a <= a + b, using=[h])