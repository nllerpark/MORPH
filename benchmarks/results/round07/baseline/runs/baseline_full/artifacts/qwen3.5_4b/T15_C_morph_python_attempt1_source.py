def T15_thm(a: Rat) -> Prop:
    h = assume(a != 0)
    with induction(0):
        with base_case():
            pass
        with inductive_step() as (k, ih):
            a_k = k
            assert a_k > 0 or a_k < 0
            h1 = have((a_k / a_k == 1), using=[h])
    return h1