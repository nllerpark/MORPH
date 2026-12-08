def T15_thm(a: Rat) -> Prop:
    h_nonzero = assume(a != 0)
    # Definition of division: x / y = x * (1/y). For rationals, if a = p/q, then 1/a = q/p.
    # Then a/a = (p/q) * (q/p) = (p*q)/(q*p) = 1.
    h_one = have(a / a == 1, using=[h_nonzero])
    return h_one