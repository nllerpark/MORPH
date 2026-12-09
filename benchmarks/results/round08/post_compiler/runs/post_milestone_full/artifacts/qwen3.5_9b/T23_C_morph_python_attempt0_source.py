def T23_thm(a: Nat, b: Nat) -> Prop:
    h = assume(a <= b)
    with case_split(a == b):
        with case_pos() as hp_eq:
            h1 = have(3 * a + 2 <= 3 * b + 5, using=[hp_eq])
            return h1
        with case_neg() as hp_lt:
            h2 = have(a < b)
            h3 = have(exists(k: Nat, k > 0 and b == a + k), witness=1)
            h4 = have(3 * a + 2 <= 3 * (a + 1) + 5)
            h5 = have(3 * (a + 1) + 5 <= 3 * b + 5, using=[h2])
            return h4 and h5