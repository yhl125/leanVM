# The tag is private advice. Every unselected count must encode zero.
def dispatch_direct(tag, squares, base, a, ta, ma, la, b, tb, mb, lb, c, tc, mc, lc):
    if tag == 18:
        assert a != 1
        assert b == 1
        assert c == 1
        verify_mldsa_leaf(a, squares, ta, ma, la, base)
    elif tag == 19:
        assert a == 1
        assert b != 1
        assert c == 1
        dsa65_verify_mldsa_leaf(b, squares, tb, mb, lb, base)
    else:
        assert tag == 20
        assert a == 1
        assert b == 1
        assert c != 1
        dsa87_verify_mldsa_leaf(c, squares, tc, mc, lc, base)
    return
