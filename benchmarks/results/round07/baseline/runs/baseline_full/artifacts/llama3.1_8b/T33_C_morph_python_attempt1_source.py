def T33_thm(P: Prop, Q: Prop, R: Prop) -> Prop:
    h1 = have(P implies Q, using=certify(P implies Q))
    with case_split(P implies Q, proves=lambda h2: have(Q implies R, using=h2))
    with case_pos() as h3:
        h4 = certify(P implies R)
    with case_neg() as h5:
        h6 = certify(not (P implies R))
    with induction(P implies Q):
        with base_case():
            h7 = certify(P implies R)
        with inductive_step() as (h8, ih):
            h9 = certify(P implies R)
    return h4 or h6 or h9