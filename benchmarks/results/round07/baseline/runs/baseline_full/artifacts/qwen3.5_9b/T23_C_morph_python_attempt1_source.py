def T23_thm(a: Nat, b: Nat) -> Prop:
    h = assume(a <= b)
    with induction(b):
        with base_case():
            return 3*a + 2 <= 5
        with inductive_step() as (k, ih):
            # Inductive hypothesis: forall x, x <= k -> 3*x + 2 <= 3*k + 5
            h_next = assume(a <= k + 1)
            # Case split on whether a <= k
            with case_split(a <= k, proves=ih):
                pass
            with case_pos():
                return ih
            with case_neg():
                # Here we have a > k. Since a and k are naturals, a >= k + 1.
                # Combined with h_next (a <= k + 1), we get a = k + 1.
                h_eq = assume(a == k + 1)
                return 3*(k + 1) + 2 <= 3*(k + 1) + 5