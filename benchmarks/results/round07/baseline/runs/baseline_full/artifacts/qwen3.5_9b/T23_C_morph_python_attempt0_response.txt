```python
def T23_thm(a: Nat, b: Nat) -> Prop:
    h = assume(a <= b)
    with induction(b):
        with base_case():
            return 3*a + 2 <= 3*0 + 5
        with inductive_step() as (k, ih):
            # Assume a <= k implies 3a+2 <= 3k+5 (ih)
            # We need to prove: a <= k+1 implies 3a+2 <= 3(k+1)+5
            h_next = assume(a <= k + 1)
            # Since a <= k+1, either a <= k or a = k+1
            with case_split(a <= k, proves=ih):
                pass
            with case_pos():
                return ih
            with case_neg():
                # Here a = k+1. We know 3a+2 <= 3k+5 from ih? No, ih is for a<=k.
                # If a = k+1, then a > k, so ih doesn't apply directly.
                # We must use the fact that if a <= k+1 and we are in the neg branch of (a<=k),
                # it implies a = k+1.
                # But wait, the induction hypothesis `ih` is: forall x, x <= k -> 3x+2 <= 3k+5.
                # We have a <= k+1.
                # Case 1: a <= k. Then by ih, 3a+2 <= 3k+5. Since 3k+5 < 3k+6 = 3(k+1)+5, we are done.
                # Case 2: