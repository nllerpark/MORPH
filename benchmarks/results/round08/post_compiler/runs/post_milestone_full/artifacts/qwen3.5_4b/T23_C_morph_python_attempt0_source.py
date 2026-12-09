def T23_thm(a: Nat, b: Nat) -> Prop:
    h = assume(a <= b)
    with induction(b) as (k, ih):
        with base_case():
            h1 = certify(k == 0)
            h2 = have(3 * k + 2 <= 3 * k + 5, using=[h1])
            h3 = have(3 * 0 + 2 <= 3 * 0 + 5, using=[h2])
        with inductive_step() as (k, ih):
            h4 = have(k + 1 <= b, using=[h])
            h5 = have(3 * (k + 1) + 2 <= 3 * (k + 1) + 5, using=[ih])
            h6 = have(3 * k + 3 + 2 <= 3 * k + 3 + 5, using=[h5])
            h7 = have(3 * k + 5 <= 3 * k + 5, using=[h6])
    return ih