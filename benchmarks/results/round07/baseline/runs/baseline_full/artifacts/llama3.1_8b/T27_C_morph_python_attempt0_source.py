def T27_thm(n: Nat) -> Prop:
    h = certify(n >= 0)
    with induction(n):
        with base_case():
            h1 = have(exists(m, Nat, m == 2 * 0), witness=0)
        with inductive_step() as (k, ih):
            h2 = have(exists(m, Nat, m == 2 * (S k)), witness=S(S k * 2))
            h3 = have(m == 2 * k, using=h2)
            h4 = have(exists(m, Nat, m == 2 * (S k)), witness=S k)
            h_final = h4
    return h_final