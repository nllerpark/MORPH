def T15_thm(a: Rat) -> Prop:
    h = assume(a != 0)
    with induction(0):
        with base_case():
            return have((a / a == 1), using=[h])
        with inductive_step() as (k, ih):
            return ih