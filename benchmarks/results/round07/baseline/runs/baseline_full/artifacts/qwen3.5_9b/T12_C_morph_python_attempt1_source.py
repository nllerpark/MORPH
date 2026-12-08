def T12_thm(a, b, c: Real) -> Prop:
    h = assume(True)
    return ((a - b)**2 + (b - c)**2 + (c - a)**2 >= 0) implies (ab + bc + ca <= a**2 + b**2 + c**2)