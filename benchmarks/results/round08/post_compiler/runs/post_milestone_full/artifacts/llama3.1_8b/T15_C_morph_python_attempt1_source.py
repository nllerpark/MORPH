def T15_thm(a: Rat) -> Prop:
    h = implies(a != 0, a / a == 1)
    with case_split(a == 0, proves=lambda P: P):
        with case_pos() as ha:
            h1 = have(a / a == 1)
            return h1
        with case_neg() as ha:
            return h
    return h