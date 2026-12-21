# Hash the 88 bytes of the lane domain, scheme word, count and slot digest.
def lane_digest(tag: Const, domain: Const, size, low, high):
    bits = HeapBuf(30)
    hint_decompose_bits_exponent(bits, size, 30)
    power = 1
    n = 0
    for j in unroll(0, 30):
        b = bits[GEN ** j]
        assert b == b * b
        power *= 1 + b * (1 + GEN ** (2 ** j))
        n += b * const(2 ** j)
    assert power == size
    a, b = split_limbs(low)
    c, d = split_limbs(high)
    out = StackBuf(2)
    keccak_cells([domain, 0, const(tag * 2 ** 120), n + Y_TOWER * a, b + Y_TOWER * c, d], out, len=88)
    return out[0], out[1]

def common_statement(iv0, iv1, x0, x1, s0, s1, a0, a1, b0, b1, lane87_0, lane87_1, da0, da1, defer):
    cells = StackBuf(STMT_CELLS + 6)
    cells[0] = iv0
    cells[1] = iv1
    cells[2] = x0
    cells[3] = x1
    cells[4] = s0
    cells[5] = s1
    cells[6] = a0
    cells[7] = a1
    cells[8] = b0
    cells[9] = b1
    cells[10] = lane87_0
    cells[11] = lane87_1
    cells[12] = da0
    cells[13] = da1
    for p in unroll(0, STMT_PAIRS):
        pack_pair(cells, 14 + 3 * p, defer[GEN ** (2 * p)], defer[GEN ** (2 * p + 1)])
    if const(DEFER_STMT_CELLS % 2 == 1):
        pack_last(cells, 14 + 3 * STMT_PAIRS, defer[GEN ** (DEFER_STMT_CELLS - 1)])
    out = StackBuf(2)
    keccak_cells(cells, out)
    return out[0], out[1]
