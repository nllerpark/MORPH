def T08_thm(a: Real, b: Real) -> Prop:
    h = assume(a >= 0 and b >= 0)
    with case_split(a == 0 or b == 0, proves=True):
        pass
    with case_pos() as ha:
        with case_pos() as hb:
            h1 = have((a - b)**2 >= 0)
            h2 = have((a - b)**2 == a**2 - 2*a*b + b**2, using=[h1])
            h3 = have(a**2 - 2*a*b + b**2 >= 0, using=[h1, h2])
            h4 = have(2*a*b <= a**2 + b**2, using=[h3])
            return h4
    with case_neg() as ha:
        pass
    with case_split(b == 0 or a == 0, proves=True):
        pass
    with case_pos() as hb:
        with case_pos() as ha:
            h1 = have((a - b)**2 >= 0)
            h2 = have((a - b)**2 == a**2 - 2*a*b + b**2, using=[h1])
            h3 = have(a**2 - 2*a*b + b**2 >= 0, using=[h1, h2])
            h4 = have(2*a*b <= a**2 + b**2, using=[h3])
            return h4
    with case_neg() as hb:
        pass
    return False