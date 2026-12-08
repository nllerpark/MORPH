def T15_thm(a: Rat) -> Prop:
    h_nonzero = assume(a != 0)
    with case_pos() as hp:
        # a is positive rational, so a = p/q where p,q are positive integers
        # We need to show (p/q) / (p/q) = 1
        # Division of rationals: (p/q) / (r/s) = (p*s)/(q*r)
        # Here r=p, s=q, so result is (p*q)/(q*p) = p*q / p*q = 1
        h_div = have(a / a == 1, using=[h_nonzero])
        return h_div