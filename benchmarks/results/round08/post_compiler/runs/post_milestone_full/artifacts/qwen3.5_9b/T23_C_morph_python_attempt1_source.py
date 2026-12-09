def T23_thm(a: Nat, b: Nat) -> Prop:
    h = assume(a <= b)
    with case_split(a == b):
        with case_pos() as hp_eq:
            return 3 * a + 2 <= 3 * b + 5
        with case_neg() as hp_lt:
            h1 = have(a < b)
            h2 = have(exists(k: Nat, k > 0 and b == a + k), witness=1)
            h3 = have(3 * a + 2 <= 3 * (a + 1) + 5)
            h4 = have(3 * (a + 1) + 5 <= 3 * b + 5, using=[h1])
            return h3 and h4