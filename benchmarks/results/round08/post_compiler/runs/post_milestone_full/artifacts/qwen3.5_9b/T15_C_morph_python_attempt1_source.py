def T15_thm(a: Rat) -> Prop:
    h_nonzero = assume(a != 0)
    # Let a be represented as p/q where p, q are integers and q != 0.
    # Since a != 0, we must have p != 0.
    # We need to prove (p/q) / (p/q) == 1.
    # By definition of division for rationals: (p/q) / (r/s) = (p*s)/(q*r).
    # Here r=p and s=q, so the result is (p*q)/(q*p).
    # Since integer multiplication is commutative, p*q == q*p.
    # Therefore, (p*q)/(q*p) simplifies to 1/1, which is 1.
    return h_nonzero.implies(a / a == 1)