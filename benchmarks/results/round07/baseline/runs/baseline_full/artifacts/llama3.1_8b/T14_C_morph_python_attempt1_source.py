def T14_thm(a: Rat, b: Rat) -> Prop:
    with induction(b):
        with base_case():
            h = certify(a * 0 == 0)
        with inductive_step() as (k, ih):
            h1 = have(k != 0, using=ih)
            h2 = have(a / k * k == a, using=ih)
            h3 = have(a / k * k * k == a * k, using=h2)
            h4 = have(a / k * k == a, using=h3)
            return h4
    return certify(a / b * b == a)