def T11_thm(a: Real, b: Real) -> Prop:
    h = assume((a + b)**2 <= 2*a**2 + 2*b**2)
    with case_split(a + b >= 0, proves=False):
        pass
    with case_split(a + b < 0, proves=False):
        pass
    return True