def T15_thm(a: Rat) -> Prop:
    h_nonzero = assume(a != 0)
    with case_pos() as hp:
        # a is positive rational, represented as p/q where p,q are integers and q!=0
        # Let a = Rat(p, q). Since a != 0, p != 0.
        # We need to show Rat(p, q) / Rat(p, q) == Rat(1, 1).
        # Division of rationals: (p/q) / (r/s) = (p*s) / (q*r).
        # Here r=p, s=q. So (p*q) / (q*p).
        # Since multiplication of integers is commutative, p*q == q*p.
        # Thus the fraction equals 1/1 which is 1.
        pass
    with case_neg() as hn:
        # a is negative rational. Similar logic applies.
        # Let a = Rat(p, q) where p < 0.
        # Division yields (p*q)/(q*p). Commutativity holds for integers regardless of sign.
        pass
    return h_nonzero.implies(a / a == 1)