def T09_thm(a: Real, b: Real) -> Prop:
    h = assume(4*a*b <= (a+b)**2)
    with case_pos() as hp:
        with case_neg() as hn:
            return certify((a+b)**2 - 4*a*b == (a-b)**2 >= 0)