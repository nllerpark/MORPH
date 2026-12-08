def T25_thm() -> Prop:
    h = assume(forall(x, Int, exists(y, Int, x + y == 0)))
    with case_split(h):
        with induction(x) as (k, ih):
            with base_case():
                return True
            with inductive_step():
                return True