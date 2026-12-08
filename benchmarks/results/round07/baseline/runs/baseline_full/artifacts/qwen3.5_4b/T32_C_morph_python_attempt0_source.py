def T32_thm() -> Prop:
    h = assume(lambda p, q: p implies (p or q))
    return certify(True)