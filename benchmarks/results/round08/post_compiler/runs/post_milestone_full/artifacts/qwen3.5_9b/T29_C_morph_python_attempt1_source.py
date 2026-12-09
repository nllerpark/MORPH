def T29_thm() -> Prop:
    h = assume(forall(x, Real, exists(y, Real, x + y == 0)))
    with case_split(h):
        with induction(x) as (k, ih):
            with base_case():
                return True
            with inductive_step():
                return True