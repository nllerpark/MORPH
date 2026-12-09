def T21_thm(a: Int, b: Int, c: Int) -> Prop:
    h = assume(a <= b)
    have(exists(k, Nat, a + k == b), using=[h])
    k = witness(have(exists(k, Nat, a + k == b), using=[h]))
    h_eq = assume(a + k == b)
    # Add c to both sides of the equality
    h_add_c = have((a + k) + c == (b + c), using=[h_eq])
    # Rearrange LHS: (a + c) + k
    h_assoc = have((a + c) + k == (a + k) + c, using=[])
    h_lhs = have((a + c) + k == b + c, using=[h_add_c, h_assoc])
    # Since k is Nat, (a+c)+k implies a+c <= b+c by definition of Int order
    return exists(k, Nat, (a + c) + k == b + c)