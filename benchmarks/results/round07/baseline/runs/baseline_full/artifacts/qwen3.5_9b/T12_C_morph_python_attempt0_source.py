def T12_thm(a, b, c: Real) -> Prop:
    h = assume(True)
    with case_pos() as hp:
        pass
    with case_neg() as hn:
        pass
    return (a - b)**2 + (b - c)**2 + (c - a)**2 >= 0 implies (ab + bc + ca <= a**2 + b**2 + c**2)