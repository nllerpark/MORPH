def T23_thm(a: Nat, b: Nat) -> Prop:
    h = assume(a <= b)
    with induction(b) as (k, ih):
        with base_case():
            h0 = certify(k == 0)
            h1 = have(3 * k + 2 <= 3 * k + 5, using=[h0])
            h2 = have(3 * 0 + 2 <= 3 * 0 + 5, using=[h1])
        with inductive_step() as (k, ih):
            h3 = have(k + 1 <= b, using=[h])
            h4 = have(3 * (k + 1) + 2 <= 3 * (k + 1) + 5, using=[ih])
            h5 = have(3 * k + 3 + 2 <= 3 * k + 3 + 5, using=[h4])
            h6 = have(3 * k + 5 <= 3 * k + 5, using=[h5])
    return certify(3 * a + 2 <= 3 * b + 5, using=[ih])