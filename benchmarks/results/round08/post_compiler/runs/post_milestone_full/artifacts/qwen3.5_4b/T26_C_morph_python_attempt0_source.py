def T26_thm() -> Prop:
    with induction(0) as (k, ih):
        with base_case():
            h_base = have(exists(y, Int, y == 1), witness=1)
        with inductive_step() as (k, ih):
            h_step = have(exists(y, Int, y == k + 2), witness=k + 2, using=[ih])
    return certify(forall(x, Int, exists(y, Int, y == x + 1)), proof=[h_base, h_step])