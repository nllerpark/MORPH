def T25_thm() -> Prop:
    with induction(0):
        with base_case():
            h1 = have(exists(y, Int, 0 + y == 0), witness=0)
            return certify(h1)
        with inductive_step() as (k, ih):
            h2 = assume(k + y_k == 0)
            h3 = have(exists(y, Int, k + 1 + y == 0), witness=-k-1)
            h4 = have(exists(y, Int, k + 1 + y == 0), using=[h3])
            return certify(h4)
    return certify(forall(x, Int, exists(y, Int, x + y == 0)))