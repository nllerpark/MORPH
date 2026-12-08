def T27_thm(n: Nat) -> Prop:
    with induction(n):
        with base_case():
            return have(0 == 2 * 0)
        with inductive_step() as (k, ih):
            m = k + 1
            return have((k + 1) * 2 == 2 * (k + 1), using=[ih])
    return exists(m, Nat, m == 2 * n)