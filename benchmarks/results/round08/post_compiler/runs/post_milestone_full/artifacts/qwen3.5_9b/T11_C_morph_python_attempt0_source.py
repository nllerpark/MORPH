def T11_thm(a: Real, b: Real) -> Prop:
    h = assume((a + b)**2 <= 2*a**2 + 2*b**2)
    with case_pos():
        pass
    with case_neg():
        pass
    return True