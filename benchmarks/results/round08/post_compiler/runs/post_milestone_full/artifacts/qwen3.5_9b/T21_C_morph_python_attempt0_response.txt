```python
def T21_thm(a: Int, b: Int, c: Int) -> Prop:
    h = assume(a <= b)
    with case_pos() as hp:
        have(hp + c <= hp + c, using=[hp]) # This is trivially true but we need to derive the relation
        # Actually, let's use the definition of <= for integers.
        # a <= b means exists k >= 0 such that a + k = b.
        pass
    # Let's restart with a direct algebraic manipulation using MORPH's capabilities for Ints.
    # We need to show a+c <= b+c given a<=b.
    # In integer logic, x <= y iff exists k: Nat, x + k = y.
    
    h_exists_k = have(exists(k, Nat, a + k == b), using=[h])
    k = witness(h_exists_k)
    h_eq = assume(a + k == b)
    
    # We need to show a + c <= b + c
    # Substitute b: b + c = (a + k) + c = a + (k + c)
    # Since k is Nat and c is Int, k+c might not be Nat if c is negative.
    # However, the definition of <= for Ints usually relies on the order property.
    # Let's try to construct the witness for a+c <= b+c.
    # We know a + k = b. Add c to both sides: a + k + c = b + c.
    # By associativity: (a + c) + k = b + c.
    # Since k is Nat, if we can show that adding k preserves the inequality direction or equality structure...