def T35_thm() -> Prop:
    h1 = certify(3**2 + 4**2 == 25)
    h2 = certify(5**2 == 25)
    return (3**2 + 4**2 == 5**2)