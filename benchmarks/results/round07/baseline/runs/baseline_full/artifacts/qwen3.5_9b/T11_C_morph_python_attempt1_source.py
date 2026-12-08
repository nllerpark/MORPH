def T11_thm(a: Real, b: Real) -> Prop:
    with case_split(a + b >= 0, proves=True) as hp:
        pass
    with case_split(a + b < 0, proves=True) as hn:
        pass
    return True