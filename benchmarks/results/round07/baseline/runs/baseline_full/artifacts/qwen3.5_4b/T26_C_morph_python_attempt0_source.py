def T26_thm() -> Prop:
    with induction(0):
        with base_case():
            h0 = have(exists(y, Int, y == 1), witness=1)
        with inductive_step() as (k, ih):
            h_k = ih
            h_new = have(exists(y, Int, y == k + 2), witness=k + 2)
    return certify(forall(x, Int, exists(y, Int, y == x + 1)), using=[h0, h_new])