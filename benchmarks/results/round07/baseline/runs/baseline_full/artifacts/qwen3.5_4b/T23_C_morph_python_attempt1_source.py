def T23_thm(a: Nat, b: Nat) -> Prop:
    h = assume(a <= b)
    with induction(b) as (k, ih):
        with base_case():
            h0 = have(3 * 0 + 2 <= 3 * 0 + 5)
        with inductive_step() as (k, ih):
            h1 = have(k + 1 <= b, using=[h])
            h2 = have(3 * (k + 1) + 2 <= 3 * (k + 1) + 5, using=[ih])
    return certify(3 * a + 2 <= 3 * b + 5, using=[h2])