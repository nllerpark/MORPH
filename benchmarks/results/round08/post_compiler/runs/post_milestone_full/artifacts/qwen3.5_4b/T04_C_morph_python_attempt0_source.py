def T04_thm(a: Real, b: Real) -> Prop:
    h1 = have((a + b)**2 + (a - b)**2 == 2*a**2 + 2*b**2, using=[assume(True)])
    with case_pos() as hp:
        a_val = a
        b_val = b
        with induction(a_val) as (k, ih):
            pass
    h2 = have((a + b)**2 == a**2 + 2*a*b + b**2)
    h3 = have((a - b)**2 == a**2 - 2*a*b + b**2)
    h4 = have(h1, using=[h2, h3])
    return h4