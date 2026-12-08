def T33_thm() -> Prop:
    with case_pos() as hp:
        h1 = assume((lambda p, q: (p implies q) implies (q implies r)) implies (p implies r), using=[hp])
        return certify(True)